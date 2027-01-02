import LongProfile
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : V} {p : ℕ}

def FivePairs (G : SimpleGraph V) (r : V) (p : ℕ) (C : Config V) :=
  C r = 0 ∧ ceilingMass C = p+1 ∧
  (∀ i, C i = 0 ∨ C i%2 = 1) ∧
  2 ≤ pairMass C ∧ pairMass C ≤ 5 ∧
  pairMass C + Fintype.card V = p+1+(univ.filter (fun z => C z = 0)).card ∧
  (∀ i, 2 ≤ C i → Deep G r i ∧ (∀ j, G.Adj i j → 0 < C j) ∧
     (3 ≤ pairMass C → ∀ a, LongWay G r i a → C a = 0)) ∧
  (SplitLong G r → 3 ≤ pairMass C)

theorem five_pair_test (ways : TwoLong G r)
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r) :
    (∀ C : Config V, p < ceilingMass C → Produces G C (pile r 2)) ↔
      ∀ C : Config V, FivePairs G r p C → Produces G C (pile r 2) := by
  constructor
  · intro odd C test
    exact odd C (by rw [test.2.1]; omega)
  intro check D big
  by_contra no
  obtain ⟨A,mass,fail,live⟩ := odd_minimal D big no
  obtain ⟨C,h,eq,par⟩ := long_profile (show LongFailure G r p A from ⟨base,mass,fail,live⟩)
  have lo := h.floor
  have hi := h.short ways
  have order := order_le_rooted_sufficient r base
  have total := RootTree.mass_decompose C
  apply h.fail
  apply check
  refine ⟨h.root,eq,par,by omega,by omega,?_,?_,?_⟩
  · have point (i : V) : C i/2 + 1 = (C i+1)/2 + (if C i = 0 then 1 else 0) := by
      have := par i
      split <;> omega
    have sum := sum_congr (s₁ := univ) rfl fun i _ => point i
    rw [sum_add_distrib,sum_add_distrib] at sum
    simp only [sum_const,card_univ,smul_eq_mul,Nat.mul_one,sum_boole,Nat.cast_id] at sum
    unfold pairMass ceilingMass at *
    omega
  · intro i pair
    exact ⟨h.deep pair,h.live i pair,fun large _ path =>
      (h.vacant (by omega) pair path).1⟩
  intro split
  have := h.split_size ways split
  omega

end Pebbling
#print axioms Pebbling.five_pair_test
