import LongSpread
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : V} {p : ℕ} {D : Config V}

theorem long_profile (h : LongFailure G r p D) :
    ∃ C : Config V, LongFailure G r p C ∧ ceilingMass C = p+1 ∧
      ∀ i, C i = 0 ∨ C i%2 = 1 := by
  classical
  let bad (n : ℕ) := ∃ C : Config V, (∑ z,C z) = n ∧ LongFailure G r p C
  have ex : ∃ n,bad n := ⟨_,D,rfl,h⟩
  obtain ⟨C,eq,f⟩ := Nat.find_spec ex
  have reduce (i) (hi : 2 ≤ C i) : C i%2 = 1 ∧ ceilingMass C = p+1 := by
    by_contra no
    let B := C - pile i 1
    have sub : B ≤ C := fun z => Nat.sub_le _ _
    have size : (∑ z,B z)+1 = ∑ z,C z := by
      have one : (∑ z,pile i 1 z) = 1 := by simp [pile]
      rw [← one,← sum_add_distrib]
      apply sum_congr rfl
      intro z _
      by_cases e : z = i <;> simp [B,pile,e]; omega
    have ceil : ceilingMass B + C i%2 = ceilingMass C := by
      have one : (∑ z,pile i (C i%2) z) = C i%2 := by simp [pile]
      unfold ceilingMass
      conv_lhs => rhs; rw [← one]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro z _
      by_cases e : z = i <;> simp [B,pile,e]; omega
    have big := f.big
    have remain : LongFailure G r p B := by
      refine ⟨f.base,by omega,fun yes => f.fail ((Produces.of_le sub).trans yes),?_⟩
      intro x pair y edge
      have live := f.live x (pair.trans (sub x)) y edge
      by_cases e : y = i <;> simp [B,pile,e]; all_goals omega
    have := Nat.find_min' ex (m := ∑ z,B z) ⟨B,rfl,remain⟩
    omega
  have order := order_le_rooted_sufficient r f.base
  have := f.floor
  obtain ⟨i,_,hi,_⟩ := pair_units (C := C) (by omega)
  refine ⟨C,f,(reduce i hi).2,?_⟩
  intro z
  by_cases large : 2 ≤ C z
  · exact Or.inr (reduce z large).1
  omega

end Pebbling
#print axioms Pebbling.long_profile
