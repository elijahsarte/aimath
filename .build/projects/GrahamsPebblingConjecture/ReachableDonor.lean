import RowUpgrade
import RadiusSmall
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : V} {p : ℕ}

theorem reachable_donor (D : Config V) (big : p < ceilingMass D)
    (fail : ¬ Produces G D (pile r 2)) :
    ∃ C : Config V, Produces G D C ∧ p < ceilingMass C ∧ ¬ Produces G C (pile r 2) ∧
      ∀ i, 2 ≤ C i → ∀ j, G.Adj i j → 0 < C j := by
  classical
  let bad (n : ℕ) := ∃ C : Config V, (∑ z,C z) = n ∧ Produces G D C ∧ p < ceilingMass C ∧
    ¬ Produces G C (pile r 2)
  have ex : ∃ n,bad n := ⟨_,D,rfl,Produces.of_le (le_refl D),big,fail⟩
  obtain ⟨C,eq,orig,mass,no⟩ := Nat.find_spec ex
  refine ⟨C,orig,mass,no,?_⟩
  intro i hi j edge
  by_contra! zero
  let R := C-pile i 2
  let A := R+pile j 1
  have split : R+pile i 2 = C := by
    ext z
    by_cases e : z = i
    · subst z; simp [R,pile]; omega
    simp [R,pile,e]
  have reach : Produces G C A := by
    have h := (Produces.of_le (le_refl R)).add (Produces.move edge)
    rw [split] at h
    exact h
  obtain ⟨total,ceil⟩ := remove_pair_mass C i hi
  have stock : ceilingMass A = ceilingMass R + 1 := by
    have one : (∑ z,pile j 1 z) = 1 := by simp [pile]
    unfold ceilingMass
    conv_rhs => rhs; rw [← one]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases e : z = j
    · subst z
      simp [A,R,pile,edge.ne.symm,Nat.eq_zero_of_le_zero zero]
    simp [A,e,pile]
  have lower := Nat.find_min' ex (m := ∑ z,A z)
    ⟨A,rfl,orig.trans reach,by rw [stock]; exact ceil.symm ▸ mass,fun yes => no (reach.trans yes)⟩
  have size : (∑ z,A z) = (∑ z,R z)+1 := by simp [A,Pi.add_apply,sum_add_distrib,pile]
  change (∑ z,R z)+2 = _ at total
  omega

end Pebbling
#print axioms Pebbling.reachable_donor
