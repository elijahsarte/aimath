import WaveCut
namespace Pebbling.WaveCut
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i : V} {A X : Finset V} {P Q : Config V}

theorem limit (h : WaveCut G r A X P Q)
    (count : A.card + X.card ≤ 4) (outside : i ∉ insert r (A ∪ X))
    (source : Produces G Q (pile i 2))
    (base : ∀ D : Config V, Fintype.card V+1 ≤ ∑ z,D z → Solvable G D r) : False := by
  classical
  let Z := insert r (A ∪ X)
  have card : Z.card ≤ 5 := by
    rw [show Z = insert r (A ∪ X) from rfl,card_insert_of_notMem h.out,
      card_union_of_disjoint h.dis]
    omega
  let B : Config V := fun z => (if z ∈ Z then 0 else 1) + pile i 6 z
  have mass : Fintype.card V+1 ≤ ∑ z,B z := by
    have eq : (∑ z,if z ∈ Z then 0 else 1 : ℕ) + Z.card = Fintype.card V := by
      have ind : (∑ z,if z ∈ Z then 1 else 0 : ℕ) = Z.card := by simp
      conv_lhs => rhs; rw [← ind]
      rw [← sum_add_distrib]
      have point (z : V) : (if z ∈ Z then 0 else 1)+(if z ∈ Z then 1 else 0) = (1 : ℕ) := by split <;> rfl
      simp [point]
    simp [B,sum_add_distrib,pile]
    omega
  have lim := parityPotential_solvable (cost G r A X P Q) (fee r A X)
    small h.edge (base B mass)
  have atRoot : fee r A X r = 8 := by simp [fee]
  rw [atRoot] at lim
  let W := cost G r A X P Q
  let O := fee r A X
  change 8 ≤ ∑ v, (2*W v*(B v/2)+O v*(B v%2)) at lim
  have point (v : V) : 2*W v*(B v/2)+O v*(B v%2) = pile i 6 v := by
    by_cases e : v = i
    · subst v
      simp only [mem_insert,mem_union,not_or] at outside
      simp [W,O,cost,fee,B,Z,pile,outside.1,outside.2.1,outside.2.2,source]
    by_cases z : v ∈ Z
    · simp [B,z,pile,e]
    have out := z
    simp only [Z,mem_insert,mem_union,not_or] at out
    simp [B,z,pile,e,O,fee,out.1,out.2.1,out.2.2]
  simp_rw [point] at lim
  simp [pile] at lim

end Pebbling.WaveCut
#print axioms Pebbling.WaveCut.limit
