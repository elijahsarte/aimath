import GatewayOdd

namespace Pebbling
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem gateway_allocation (L : Finset I) (i j : I) (hi : i ∈ L)
    (hj : j ∈ L) (ne : i ≠ j) (e : I → ℕ) (p a b : ℕ)
    (heavy : ∀ x ∈ L, p < e x)
    (room : a+b+2 ≤ ∑ x ∈ L, (e x - p)) :
    ∃ A B : I → ℕ, (∑ x, A x) = a ∧ (∑ x, B x) = b ∧
      (∀ x, A x + B x ≤ e x - p) ∧
      p + A i + B i < e i ∧ p + A j + B j < e j ∧
      (∀ x ∉ L, A x + B x = 0) := by
  let keep := pile i 1 + pile j 1
  let free := fun x => if x ∈ L then e x - p - keep x else 0
  have bound (x) (hx : x ∈ L) : keep x ≤ e x - p := by
    have := heavy x hx
    by_cases a : x=i
    · subst x; simp [keep,pile,ne]; omega
    by_cases d : x=j
    · subst x; simp [keep,pile,ne.symm]; omega
    simp [keep,pile,a,d]
  have eq : (∑ x, free x) + 2 = ∑ x ∈ L, (e x-p) := by
    have amount : (∑ x ∈ L, keep x) = 2 := by
      simp [keep,Pi.add_apply,sum_add_distrib,pile,hi,hj]
    have all : (∑ x, free x) = ∑ x ∈ L, free x :=
      (sum_subset (subset_univ L) (fun x _ h => by simp [free,h])).symm
    rw [all,← amount,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    simp [free,hx,bound x hx]
  obtain ⟨Q,fit,total⟩ := subconfig_of_size free (a+b) (by omega)
  obtain ⟨A,le,size⟩ := subconfig_of_size Q a (by omega)
  let B := Q-A
  have split (x) : A x + B x = Q x := Nat.add_sub_of_le (le x)
  have sizeB : (∑ x, B x) = b := by
    have h := sum_congr (s₁ := univ) rfl (fun x _ => split x)
    rw [sum_add_distrib,size,total] at h
    omega
  refine ⟨A,B,size,sizeB,?_,?_,?_,?_⟩
  · intro x
    rw [split]
    apply (fit x).trans
    unfold free
    split
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  · have h := fit i
    have := heavy i hi
    simp [free,keep,hi,pile,ne] at h
    have := split i
    omega
  · have h := fit j
    have := heavy j hj
    simp [free,keep,hj,pile,ne.symm] at h
    have := split j
    omega
  intro x hx
  have h := fit x
  simpa [split,free,hx] using h

end Pebbling
#print axioms Pebbling.gateway_allocation
