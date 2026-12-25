module
public import OverfullConjecture.Quota

@[expose] public section
namespace OverfullConjecture.Quota

variable {V : Type}

def Meets (rs : List (Row V)) (es : List (V × V)) :=
  ∀ r ∈ rs, r.demand ≤ total r.credit es

def spend (e : V × V) (r : Row V) : Row V :=
  { r with demand := r.demand - r.credit e }

theorem meets_cons (rs : List (Row V)) (e : V × V) (es : List (V × V)) :
    Meets rs (e :: es) ↔ Meets (rs.map (spend e)) es := by
  simp [Meets, List.mem_map, spend, total, Nat.add_comm]

/-- A refutation tree branches on every affordable first edge. The budget
is the maximum target credit allowed in a counterexample. -/
inductive Blocked (E : V → V → Prop) (g : V × V → Nat) :
    List V → List (Row V) → Nat → Prop
  | node {vs rs b} (pending : ¬ Meets rs [])
      (next : ∀ x y rest, E x y → List.Perm vs (x :: y :: rest) →
        g (x,y) ≤ b → Blocked E g rest (rs.map (spend (x,y))) (b - g (x,y))) :
      Blocked E g vs rs b

variable {E : V → V → Prop} {g : V × V → Nat} {vs : List V}
  {rs : List (Row V)} {b : Nat}

theorem blocked_iff :
    Blocked E g vs rs b ↔
      ∀ es, Packing E vs es → Meets rs es → b < total g es := by
  constructor
  · intro h es pack
    induction pack generalizing rs b with
    | empty => cases h with | node pending _ => exact fun ok => False.elim (pending ok)
    | @take _ _ x y _ he perm _ ih =>
      intro ok
      cases h with
      | node _ next =>
        rw [meets_cons] at ok
        simp only [total, List.map_cons, List.sum_cons]
        by_cases affordable : g (x,y) ≤ b
        · have bound := ih (next _ _ _ he perm affordable) ok
          unfold total at bound
          omega
        · omega
  · suffices ∀ n, vs.length ≤ n →
        (∀ es, Packing E vs es → Meets rs es → b < total g es) →
        Blocked E g vs rs b from this _ (Nat.le_refl _)
    intro n
    induction n generalizing vs rs b with
    | zero =>
      intro size valid
      refine .node (fun ok => ?_) ?_
      · simpa [total] using valid [] (.empty vs) ok
      · intro x y rest _ perm
        have := perm.length_eq
        simp at this
        omega
    | succ n ih =>
      intro size valid
      refine .node (fun ok => ?_) ?_
      · simpa [total] using valid [] (.empty vs) ok
      · intro x y rest he perm affordable
        apply ih
        · have := perm.length_eq
          simp at this
          omega
        · intro es pack ok
          have := valid _ (.take he perm pack) ((meets_cons ..).mpr ok)
          simp only [total, List.map_cons, List.sum_cons] at this ⊢
          omega

/-- Each restored row can serve as a premise for later rows. -/
inductive Restore (E : V → V → Prop) (vs : List V) :
    List (Row V) → List (Row V) → Prop
  | done (rs : List (Row V)) : Restore E vs rs rs
  | step {rs all : List (Row V)} (t : Row V)
      (cert : t.demand = 0 ∨ Blocked E t.credit vs rs (t.demand - 1))
      (tail : Restore E vs (t :: rs) all) : Restore E vs rs all

theorem Restore.correct {all : List (Row V)} (h : Restore E vs rs all)
    {es} (pack : Packing E vs es) : Meets rs es ↔ Meets all es := by
  induction h with
  | done => rfl
  | step t cert _ ih =>
    rw [← ih]
    constructor
    · intro ok r mem
      rcases List.mem_cons.mp mem with eq | mem
      · subst r
        rcases cert with zero | blocked
        · omega
        · have := blocked_iff.mp blocked es pack ok
          omega
      · exact ok r mem
    · exact fun ok r mem => ok r (List.mem_cons_of_mem _ mem)

end OverfullConjecture.Quota
