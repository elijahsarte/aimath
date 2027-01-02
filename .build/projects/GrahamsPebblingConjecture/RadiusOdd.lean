import RadiusFour
namespace Pebbling
open Finset SimpleGraph
variable {I : Type*} [DecidableEq I] [Fintype I] {H : SimpleGraph I}
    {t : I} {p : ℕ}

theorem radius_odd
    (cover : ∀ i, i ≠ t → ¬ H.Adj i t → ∃ w, H.Adj i w ∧ H.Adj w t)
    (base : ∀ D : Config I, p ≤ ∑ z,D z → Solvable H D t)
    (Q : Config I) (big : p < ceilingMass Q) : Produces H Q (pile t 2) := by
  by_contra fail
  have order := order_le_rooted_sufficient t base
  obtain ⟨zero,direct,empty⟩ := radius_small order base big fail
  have sparse_pair {i w : I} (hi : 2 ≤ Q i) (a : H.Adj i w) (b : H.Adj w t) :
      Q w = 0 ∧ Q i ≤ 3 ∧ ∀ j, 2 ≤ Q j → H.Adj j w → i = j :=
    ⟨(empty i w hi a b).1,radius_four base fail (empty i w hi a b).2 hi a b⟩
  let S := (univ : Finset I)
  let R := univ.filter (fun i => 2 ≤ Q i)
  have pick (i : I) : ∃ w, i ∈ R → w ∈ S ∧ H.Adj i w ∧ H.Adj w t := by
    by_cases hi : i ∈ R
    · have big := (mem_filter.mp hi).2
      have ne : i ≠ t := by
        intro e
        subst i
        have := zero
        omega
      obtain ⟨w,a,b⟩ := cover i ne (direct i big)
      exact ⟨w,fun _ => ⟨mem_univ _,a,b⟩⟩
    exact ⟨t,fun h => (hi h).elim⟩
  choose g ok using pick
  have inj : Set.InjOn g (R : Set I) := by
    intro i hi j hj eq
    have pair := sparse_pair (mem_filter.mp hi).2 (ok i hi).2.1 (ok i hi).2.2
    exact pair.2.2 j (mem_filter.mp hj).2 (eq.symm ▸ (ok j hj).2.1)
  let Z := insert t (R.image g)
  have out : t ∉ R.image g := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact (ok i hi).2.2.ne e
  have c : Z.card = R.card+1 := by
    rw [show Z = insert t (R.image g) from rfl,card_insert_of_notMem out,card_image_of_injOn inj]
  have point (i : I) : (Q i+1)/2 + (if i ∈ Z then 1 else 0) ≤ 1+(if i ∈ R then 1 else 0) := by
    by_cases hz : i ∈ Z
    · have vacant : Q i = 0 := by
        rcases mem_insert.mp hz with e|h
        · rw [e]; exact zero
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact (sparse_pair (mem_filter.mp hj).2 (ok j hj).2.1 (ok j hj).2.2).1
      simp [vacant,hz]
    by_cases hi : i ∈ R
    · have le := (sparse_pair (mem_filter.mp hi).2 (ok i hi).2.1 (ok i hi).2.2).2.1
      simp [hz,hi]; omega
    have lt : Q i < 2 := by simpa [R] using hi
    simp [hz,hi]; omega
  have bound := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib,sum_add_distrib] at bound
  simp [c] at bound
  unfold ceilingMass at big
  omega

end Pebbling
#print axioms Pebbling.radius_odd
