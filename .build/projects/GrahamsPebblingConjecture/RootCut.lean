import BypassPay
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r i : V} {R B : Finset V}

theorem root_cut (base : ∀ D : Config V, Fintype.card V ≤ ∑ x,D x → Solvable G D r)
    (source : i ∈ R) (ir : i ≠ r) (small : B.card ≤ 1)
    (sep : ∀ u ∈ R, ∀ v, G.Adj u v → v ≠ r ∧ (v ∈ R ∨ v ∈ B)) : False := by
  let Z := insert r B
  let C : Config V := fun z => (if z ∈ Z then 0 else 1) + pile i 2 z
  have mass : Fintype.card V ≤ ∑ z,C z := by
    have eq : (∑ z,if z ∈ Z then 0 else 1 : ℕ) + Z.card = Fintype.card V := by
      have ind : (∑ z,if z ∈ Z then 1 else 0 : ℕ) = Z.card := by simp
      conv_lhs => rhs; rw [← ind]
      rw [← sum_add_distrib]
      have point (z : V) : (if z ∈ Z then 0 else 1)+(if z ∈ Z then 1 else 0) = (1 : ℕ) := by split <;> rfl
      simp [point]
    have cap : Z.card ≤ B.card+1 := card_insert_le _ _
    simp [C,sum_add_distrib,pile]
    omega
  let W (v : V) := if v = r then 4 else if v ∈ R then 1 else 2
  let O (v : V) := if v = r then 4 else if v ∈ R then 0 else if v ∈ B then 2 else 0
  have cheap (v : V) : O v ≤ W v := by unfold W O; split_ifs <;> omega
  have edge {u v} (e : G.Adj u v) : 2*W v ≤ 2*W u + O v := by
    by_cases hu : u ∈ R
    · obtain ⟨ne,alt⟩ := sep u hu v e
      unfold W O
      split_ifs <;> first | omega | tauto
    unfold W O
    split_ifs <;> omega
  have lim := parityPotential_solvable W O cheap edge (base C mass)
  change O r ≤ ∑ v, (2*W v*(C v/2)+O v*(C v%2)) at lim
  have point (v : V) : 2*W v*(C v/2)+O v*(C v%2) = pile i 2 v := by
    by_cases eq : v = i
    · subst v
      simp [W,O,ir,source,C,pile]
      split <;> decide
    simp [C,pile,eq,Z,W,O]
    split_ifs <;> simp_all
  simp only [point] at lim
  simp [pile,O] at lim
end Pebbling
#print axioms Pebbling.root_cut
