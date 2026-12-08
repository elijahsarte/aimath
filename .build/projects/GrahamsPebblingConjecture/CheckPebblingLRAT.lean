import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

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

def main : List String → IO UInt32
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
    IO.eprintln "Expected DIMACS and LRAT input paths."
    return 2
