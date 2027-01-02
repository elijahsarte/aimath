import Init

/- OpenAI Codex. Scalar parts of the six-donor base experiment. -/
namespace Pebbling.SixVacant

theorem concentrate (x y live : Nat) (mass : x+y+live=6)
    (sparse : live ≤ 1) (order : y ≤ x) :
    3 ≤ x ∧ (5 ≤ x ∨ 1 ≤ y) := by omega

theorem internal (j out spare : Nat) (active : 1 ≤ out)
    (binary : spare ≤ 1) (moves : 2*out ≤ j+spare)
    (loss : j ≤ out+1) :
    (spare=0 → j=2 ∧ out=1) ∧ (j≤out → j=1 ∧ out=1) ∧
    (2≤out → j=3 ∧ out=2 ∧ spare=1) := by omega

theorem replacement (x j : Nat) (heavy : 3 ≤ x) (small : x ≤ 4)
    (distinct : j ≤ 6-x) :
    3 ≤ max j ((6-x+1)/2) + min (x-2) (3-j) := by omega

theorem split (x : Nat) (heavy : 3 ≤ x) (small : x ≤ 4) :
    2+1 ≤ x ∧ 2 ≤ 6-x ∧ 3 ≤ 6-2-1 := by omega

#print axioms concentrate
#print axioms internal
#print axioms replacement
#print axioms split
end Pebbling.SixVacant
