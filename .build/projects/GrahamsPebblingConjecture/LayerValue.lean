import PairTopUp

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem send_layer_value (C : Config (V × I)) (a t : I) (x : V) (l : I) (ne : l ≠ a) :
    sendLayerPairs C a t (x,l) = (if l = t then C (x,a)/2 else 0) + C (x,l) := by
  let f := fun z : V × I => if z.2 = a then pile (z.1,t) (C z / 2) else pile z (C z)
  calc
    _ = ∑ z, ((if z = (x,a) then (if l = t then C (x,a)/2 else 0) else 0) +
        (if z = (x,l) then C (x,l) else 0)) := by
      change (∑ z, f z) (x,l) = _
      rw [Finset.sum_apply]
      apply sum_congr rfl
      rintro ⟨v,i⟩ _
      by_cases vi : v = x
      · subst v
        by_cases ia : i = a
        · subst i; simp [f,pile,ne.symm]
        by_cases il : i = l
        · subst i; simp [f,pile,ne]
        simp [f,pile,ia,il,Ne.symm il]
      simp [f,pile,vi,Ne.symm vi,ite_apply]
    _ = _ := by rw [sum_add_distrib]; simp

end Pebbling
#print axioms Pebbling.send_layer_value
