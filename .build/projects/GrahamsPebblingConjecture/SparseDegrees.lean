import DegreeBudget

namespace Pebbling.BlockedRows
open Finset SimpleGraph
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {H : SimpleGraph I} [DecidableRel H.Adj] {G : SimpleGraph V}
    {t : I} {r : V} {p d : ℕ}

theorem sparse_degrees (f : Row.Frame G r) (cap : I → ℕ)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (localCap : ∀ i, Solvable H (pile i (cap i+1)) t)
    (ratio : 4*Fintype.card I ≤ p+d+2)
    (cost : 4*(∑ i, cutoff H cap 1 d i)+6*Fintype.card I ≤ 5*p) :
    (∀ C : Config (V × I), 5*p ≤ ∑ z, C z → Solvable (G □ H) C (r,t)) ∧
    (∀ C : Config (V × I), 5*p < ceilingMass C → Produces (G □ H) C (pile (r,t) 2)) := by
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨t⟩
  constructor
  · intro C size
    exact Pentagon.blocked_bound f cap base localCap
      (test cap 1 4 p (5*p) d (by omega) (by omega)) C size
  intro C size
  let twice := fun i => 2*cap i+1
  have local2 (i) : Produces H (pile i (twice i+1)) (pile t 2) := by
    have go := (localCap i).add (localCap i)
    rw [RootTree.join_pile,RootTree.join_pile] at go
    rw [show twice i+1 = cap i+1+(cap i+1) by unfold twice; omega]
    exact go
  have bound := sum_le_sum (s := univ) (f := cutoff H twice 2 d)
    (g := fun i => 2*cutoff H cap 1 d i+1) (fun i _ => by
      unfold cutoff twice
      split <;> omega)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one] at bound
  exact OddStock.blocked_bound f twice (double_at_twice base) local2
    (test twice 2 2 (2*p) (5*p+1) d (by omega) (by omega)) C size

end Pebbling.BlockedRows
#print axioms Pebbling.BlockedRows.sparse_degrees
