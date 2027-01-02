import TwoWaysOdd
import ExteriorChain
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p q : ℕ}

omit [DecidableEq V] in
theorem branch_ceiling (C : Config (V × I)) (X : Finset I) :
    ceilingMass (branchStock C X) = ∑ i ∈ X,layerCost C i := by
  unfold ceilingMass
  rw [Fintype.sum_prod_type,sum_comm,← sum_subset (subset_univ X)]
  · exact sum_congr rfl fun i hi => by simp [branchStock,layerCost,hi]
  intro i _ hi
  simp [branchStock,hi]

theorem exterior_split (C : Config (V × I)) (S : Finset I)
    (order : Fintype.card V ≤ p)
    (low : (∑ i ∈ S,layerCost C i) ≤ q)
    (big : q + Sᶜ.card*p < ceilingMass C) :
    ∃ D R : Config (V × I), D+R ≤ C ∧
      q + (∑ i ∈ Sᶜ,layerCost D i) ≤ ∑ z,D z ∧
      Sᶜ.card*p < ∑ i ∈ Sᶜ,layerCost R i := by
  let A := branchStock C S
  let B := branchStock C Sᶜ
  have split : A+B = C := by
    ext ⟨v,i⟩
    by_cases h : i ∈ S <;> simp [A,B,branchStock,h]
  have cost : ceilingMass A + ceilingMass B = ceilingMass C := by
    rw [branch_ceiling,branch_ceiling,sum_add_sum_compl]
    unfold ceilingMass
    rw [Fintype.sum_prod_type,sum_comm]
    rfl
  let k := q - ceilingMass A
  have eq : ceilingMass A + k = q := by
    have bound : ceilingMass A ≤ q := by rwa [branch_ceiling]
    unfold k
    omega
  have room : k ≤ ∑ z,B z/2 := by
    have cap : ceilingMass B ≤ (∑ z,B z/2) + Sᶜ.card*p := by
      rw [branch_ceiling,Fintype.sum_prod_type,sum_comm]
      have bound : (∑ i ∈ Sᶜ,layerCost C i) ≤ ∑ i ∈ Sᶜ,((∑ x,B (x,i)/2)+p) := by
        apply sum_le_sum
        intro i hi
        have lim := expensive_pair_mass (fiberAt C i)
        have z : layerCost C i ≤ (∑ x,C (x,i)/2)+Fintype.card V := by
          change ceilingMass (fiberAt C i) ≤ pairMass (fiberAt C i) + _
          omega
        simp only [B,branchStock,hi,ite_true]
        omega
      rw [sum_add_distrib,sum_const,smul_eq_mul] at bound
      exact bound.trans (Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ _)) _)
    omega
  obtain ⟨Q,fit,count⟩ := subconfig_of_size (fun z => B z/2) k room
  let D := A + (Q+Q)
  let R := B - (Q+Q)
  have point (z) : R z + (Q z+Q z) = B z := by
    have h : Q z ≤ B z/2 := fit z
    exact Nat.sub_add_cancel (by simp only [Pi.add_apply]; omega)
  refine ⟨D,R,?_,?_,?_⟩
  · intro z
    have := point z
    have bal := congrFun split z
    simp only [Pi.add_apply,D] at bal ⊢
    omega
  · have loss : (∑ i ∈ Sᶜ,layerCost D i) ≤ k := by
      rw [← count,Fintype.sum_prod_type,sum_comm]
      apply le_trans _ (sum_le_sum_of_subset (subset_univ Sᶜ))
      apply sum_le_sum
      intro i hi
      have off := mem_compl.mp hi
      unfold layerCost
      apply sum_le_sum
      intro x _
      simp [D,A,branchStock,off]
      omega
    have mass := RootTree.mass_decompose A
    unfold D at loss
    simp only [D,Pi.add_apply,sum_add_distrib,count]
    omega
  have rest : (∑ i ∈ Sᶜ,layerCost R i) + k = ceilingMass B := by
    have zero (i) (hi : i ∉ Sᶜ) (x : V) : Q (x,i) = 0 := by
      have h : Q (x,i) ≤ B (x,i)/2 := fit _
      simpa [B,branchStock,hi] using h
    rw [branch_ceiling,← count,Fintype.sum_prod_type,sum_comm]
    rw [← sum_subset (subset_univ Sᶜ) (f := fun i => ∑ x,Q (x,i)) (fun i _ hi => by simp [zero i hi])]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    unfold layerCost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have := point (x,i)
    simp only [B,branchStock,hi,ite_true] at this
    omega
  omega
end Pebbling
#print axioms Pebbling.exterior_split
