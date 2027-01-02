import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Tactic.BVDecide.LRAT.Internal.Add
import Std.Tactic.BVDecide.LRAT.Internal.Checker
import Std.Tactic.BVDecide.LRAT.Internal.Delete
import Std.Tactic.BVDecide.LRAT.Internal.Empty
import Std.Tactic.BVDecide.LRAT.Internal.Rat
import Std.Tactic.BVDecide.LRAT.Internal.Rup

open Std.Sat Std.Tactic.BVDecide

def fields (line : String) : List String :=
  (line.trimAscii.toString.splitOn " ").filter (! ·.isEmpty)

def readDimacs (file : System.FilePath) : IO (CNF Nat) := do
  let content ← IO.FS.readFile file
  let lines := (content.splitOn "\n").filter fun line =>
    let line := line.trimAscii.toString
    !line.isEmpty && !line.startsWith "c"
  let header :: lines := lines | throw (IO.userError "Missing DIMACS header")
  let ["p", "cnf", vars, count] := fields header | throw (IO.userError "Invalid DIMACS header")
  let some vars := vars.toNat? | throw (IO.userError "Invalid DIMACS variable count")
  let some count := count.toNat? | throw (IO.userError "Invalid DIMACS clause count")
  if lines.length ≠ count then throw (IO.userError "Incorrect DIMACS clause count")
  let mut clauses := #[]
  for line in lines do
    let tokens := fields line
    if tokens.getLast? ≠ some "0" then throw (IO.userError "Missing clause terminator")
    let mut literals := []
    for token in tokens.dropLast do
      let some lit := token.toInt? | throw (IO.userError "Invalid DIMACS literal")
      if lit == 0 || lit.natAbs > vars then throw (IO.userError "Literal outside the DIMACS variable range")
      literals := (lit.natAbs - 1, decide (0 < lit)) :: literals
    clauses := clauses.push (CNF.Clause.ofLiterals literals.reverse)
  return ⟨clauses⟩

namespace Streaming

open LRAT LRAT.Internal

inductive Progress where
  | next (state : State)
  | proved
  | rejected

private def toClause (literals : Array Int) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals (literals.toList.filterMap fun lit =>
    if lit == 0 then none else some (lit.natAbs - 1, 0 < lit))

def advance (state : State) : IntAction → Progress
  | .addEmpty _ hints =>
    if state.checkEmpty hints then .proved else .rejected
  | .addRup _ literals hints =>
    let clause := toClause literals
    if state.checkRup clause hints then .next (state.add clause) else .rejected
  | .addRat _ literals pivot hints ratHints =>
    let clause := toClause literals
    if state.checkRat clause ⟨pivot.1 - 1, pivot.2⟩ hints ratHints then
      .next (state.add clause)
    else
      .rejected
  | .del ids => .next (state.deleteMany ids)

def Progress.sound (before : State) : Progress → Prop
  | .next after => after.toCNF.Unsat → before.toCNF.Unsat
  | .proved => before.toCNF.Unsat
  | .rejected => True

theorem advance_sound (state : State) (action : IntAction) : (advance state action).sound state := by
  cases action with
  | addEmpty _ hints =>
    simp only [advance]
    split
    · apply CNF.unsat_of_entails_clause_unsat (c := .empty) (h1 := by simp)
      exact State.entails_clause_empty_of_checkEmpty (by assumption)
    · trivial
  | addRup _ literals hints =>
    simp only [advance]
    split
    · intro unsat
      apply CNF.unsat_of_entails_unsat (h1 := unsat)
      exact State.entails_add_of_entails_clause (State.entails_clause_of_checkRup (by assumption))
    · trivial
  | addRat _ literals pivot hints ratHints =>
    simp only [advance]
    split
    · intro unsat
      apply CNF.unsat_of_forall_exists (c2 := (state.add (toClause literals)).toCNF)
      · intro a agrees
        exact State.unsat_of_unsat_of_checkRat (by assumption) agrees
      · exact unsat
    · trivial
  | del ids =>
    intro unsat
    exact CNF.unsat_of_entails_unsat (h1 := unsat) State.entails_deleteMany

def checkChunk (state : State) (actions : Array IntAction) (index : Nat) : Nat × Progress :=
  if h : index < actions.size then
    match advance state actions[index] with
    | .next updated => checkChunk updated actions (index + 1)
    | .proved => (index + 1, .proved)
    | .rejected => (index + 1, .rejected)
  else
    (index, .next state)
termination_by actions.size - index

private theorem Progress.backwards {before after : State} {progress : Progress}
    (step : after.toCNF.Unsat → before.toCNF.Unsat) (rest : progress.sound after) :
    progress.sound before := by
  cases progress with
  | next _ => exact fun unsat => step (rest unsat)
  | proved => exact step rest
  | rejected => trivial

theorem checkChunk_sound (state : State) (actions : Array IntAction) (index : Nat) :
    (checkChunk state actions index).2.sound state := by
  rw [checkChunk]
  split
  · rename_i inside
    have step := advance_sound state actions[index]
    split
    · rename_i next eq
      rw [eq] at step
      exact Progress.backwards step (checkChunk_sound next actions (index + 1))
    · rename_i eq
      rwa [eq] at step
    · trivial
  · exact fun unsat => unsat
termination_by actions.size - index

def completeBinaryPrefix (bytes : ByteArray) : Except String Nat := do
  let mut complete := 0
  let mut remaining := 0
  let mut continued := false
  for i in [:bytes.size] do
    let byte := bytes[i]!
    if remaining == 0 then
      if byte == 'a'.toUInt8 then
        remaining := 2
      else if byte == 'd'.toUInt8 then
        remaining := 1
      else
        throw s!"Invalid binary LRAT opcode at byte {i} of the current chunk."
    else
      if byte == 0 && !continued then
        remaining := remaining - 1
        if remaining == 0 then complete := i + 1
      continued := byte >= 128
  return complete

def checkBinary (cnf : CNF Nat) (certificate : System.FilePath) : IO UInt32 := do
  let chunkSize := 4 * 1024 * 1024
  let input ← IO.FS.Handle.mk certificate .read
  let mut state := State.ofCNF cnf
  let mut partialRecord := ByteArray.empty
  let mut steps := 0
  let mut processed := 0
  let mut nextReport := 256 * 1024 * 1024
  repeat
    let bytes ← input.read chunkSize
    if bytes.isEmpty then
      let reason := if partialRecord.isEmpty then "No empty clause was proved."
        else "The last LRAT action is incomplete."
      throw (IO.userError reason)
    let bytes := partialRecord ++ bytes
    let complete ← IO.ofExcept (completeBinaryPrefix bytes)
    partialRecord := bytes.extract complete bytes.size
    if complete > 0 then
      processed := processed + complete
      let actions ← IO.ofExcept (LRAT.parseLRATProof (bytes.extract 0 complete))
      let (checked, progress) := checkChunk state actions 0
      steps := steps + checked
      match progress with
      | .next updated => state := updated
      | .proved =>
        IO.println s!"Streaming LRAT verification passed with {cnf.clauses.size} clauses and {steps} proof steps."
        return 0
      | .rejected =>
        throw (IO.userError s!"The LRAT certificate was rejected at step {steps}.")
      if processed ≥ nextReport then
        IO.println s!"Checked {steps} steps through {processed / (1024 * 1024)} MiB."
        nextReport := nextReport + 256 * 1024 * 1024

end Streaming

def main : List String → IO UInt32
  | ["--stream-binary", formula, certificate] => do
    let cnf ← readDimacs formula
    Streaming.checkBinary cnf certificate
  | [formula, certificate] => do
    let cnf ← readDimacs formula
    let proof ← LRAT.loadLRATProof certificate
    if LRAT.check proof cnf then
      IO.println s!"LRAT verification passed with {cnf.clauses.size} clauses and {proof.size} proof steps."
      return 0
    else
      IO.eprintln "The LRAT certificate was rejected."
      return 1
  | _ => do
    IO.eprintln "Expected DIMACS and LRAT paths, optionally preceded by --stream-binary."
    return 2
