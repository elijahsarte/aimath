import SparsePairs

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {I : Type*} [DecidableEq I] [Fintype I] {H : SimpleGraph I}
    [DecidableRel H.Adj] {t : I} {d : ℕ}

theorem sparse_cover (S : Finset I)
    (cover : ∀ i, i ≠ t → ¬ H.Adj i t → (univ.filter (H.Adj i)).card < d →
      ∃ w ∈ S, H.Adj i w ∧ H.Adj w t) :
    SparseBound H t d (Fintype.card I + S.card - 1) := by
  intro Q fail small
  let R := univ.filter (fun i => 2 ≤ Q i)
  have pick (i : I) : ∃ w, i ∈ R → w ∈ S ∧ H.Adj i w ∧ H.Adj w t := by
    by_cases hi : i ∈ R
    · have big := (mem_filter.mp hi).2
      have ne : i ≠ t := by
        intro e
        subst i
        have := empty_target fail
        omega
      obtain ⟨w,hw,a,b⟩ := cover i ne (no_direct fail big) (small i big)
      exact ⟨w,fun _ => ⟨hw,a,b⟩⟩
    exact ⟨t,fun h => (hi h).elim⟩
  choose g ok using pick
  have inj : Set.InjOn g (R : Set I) := by
    intro i hi j hj eq
    have pair := sparse_pair fail (mem_filter.mp hi).2 (ok i hi).2.1 (ok i hi).2.2
    exact pair.2.2 j (mem_filter.mp hj).2 (eq.symm ▸ (ok j hj).2.1)
  let Z := insert t (R.image g)
  have sub : R.image g ⊆ S := image_subset_iff.mpr fun i hi => (ok i hi).1
  have out : t ∉ R.image g := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact (ok i hi).2.2.ne e
  have c : Z.card = R.card+1 := by
    rw [show Z = insert t (R.image g) from rfl,card_insert_of_notMem out,card_image_of_injOn inj]
  have limit := card_le_card sub
  rw [card_image_of_injOn inj] at limit
  have point (i : I) : Q i + (if i ∈ Z then 1 else 0) ≤ 1+2*(if i ∈ R then 1 else 0) := by
    by_cases hz : i ∈ Z
    · have zero : Q i = 0 := by
        rcases mem_insert.mp hz with e|h
        · rw [e]; exact empty_target fail
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact (sparse_pair fail (mem_filter.mp hj).2 (ok j hj).2.1 (ok j hj).2.2).1
      simp [zero,hz]
    by_cases hi : i ∈ R
    · have le := (sparse_pair fail (mem_filter.mp hi).2 (ok i hi).2.1 (ok i hi).2.2).2.1
      simp [hz,hi]; omega
    have lt : Q i < 2 := by simpa [R] using hi
    simp [hz,hi]; omega
  have bound := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at bound
  simp [c] at bound
  omega

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.sparse_cover
