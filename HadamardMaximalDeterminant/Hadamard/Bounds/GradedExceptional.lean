module

public import Hadamard.Bounds.ExceptionalCount
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Second tier: off-diagonal correlations outside {-5,-1,3,7}.
def severeFlag23 (A : ZMatrix 23) (i j : Fin 23) : ℤ :=
  if i ≠ j ∧ gram A i j ≠ -5 ∧ gram A i j ≠ -1 ∧ gram A i j ≠ 3 ∧ gram A i j ≠ 7 then 1 else 0

def severeCount23 (A : ZMatrix 23) : ℤ := ∑ i, ∑ j, severeFlag23 A i j

theorem mod_four_severe_penalty (x : ℤ) (hm : x%4 = 3)
    (h5 : x ≠ -5) (h1 : x ≠ -1) (h3 : x ≠ 3) (h7 : x ≠ 7) : 2*x+99 ≤ x^2 := by
  have hh : x ≤ -9 ∨ 11 ≤ x := by omega
  rcases hh with hh | hh
  · have hp := mul_nonneg (show 0 ≤ -x-9 by omega) (show 0 ≤ 11-x by omega)
    nlinarith only [hp]
  · have hp := mul_nonneg (show 0 ≤ x-11 by omega) (show 0 ≤ x+9 by omega)
    nlinarith only [hp]

-- A second exceptional tier pays a total penalty of 96, not merely 32.
theorem gram23_graded_frobenius {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3) :
    2*totalGram23 A+12627+32*exceptionalCount23 A+64*severeCount23 A ≤ ∑ i, ∑ j, (gram A i j)^2 := by
  have hr (i : Fin 23) : 2*(∑ j, gram A i j)+549+32*(∑ j, exceptionalFlag23 A i j)+64*(∑ j, severeFlag23 A i j) ≤ ∑ j, (gram A i j)^2 := by
    have hp (j : Fin 23) : 2*gram A i j+3+(if i=j then 480 else 0 : ℤ)+32*exceptionalFlag23 A i j+64*severeFlag23 A i j ≤ (gram A i j)^2 := by
      by_cases h : i=j
      · subst j
        rw [gram_diag hA]
        norm_num [exceptionalFlag23,severeFlag23]
      · by_cases he : gram A i j ≠ -1 ∧ gram A i j ≠ 3
        · by_cases hs : gram A i j ≠ -5 ∧ gram A i j ≠ 7
          · have hh := mod_four_severe_penalty (gram A i j) (hm i j) hs.1 he.1 he.2 hs.2
            simp [exceptionalFlag23,severeFlag23,h,he.1,he.2,hs.1,hs.2]
            linarith only [hh]
          · have hh := mod_four_exceptional_penalty (gram A i j) (hm i j) he.1 he.2
            have hz : severeFlag23 A i j = 0 := by
              unfold severeFlag23
              split
              · rename_i hh'
                exact False.elim (hs ⟨hh'.2.1, hh'.2.2.2.2⟩)
              · rfl
            rw [hz]
            simp [exceptionalFlag23,h,he]
            linarith only [hh]
        · have hz : severeFlag23 A i j = 0 := by
            unfold severeFlag23
            split
            · rename_i hh'
              exact False.elim (he ⟨hh'.2.2.1, hh'.2.2.2.1⟩)
            · rfl
          rw [hz]
          simpa [exceptionalFlag23,h,he] using mod_four_energy (gram A i j) (hm i j)
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 23))) => hp j)
    have hs : 2*(∑ j, gram A i j)+69+480+32*(∑ j, exceptionalFlag23 A i j)+64*(∑ j, severeFlag23 A i j) ≤ ∑ j, (gram A i j)^2 := by
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hh
    omega
  unfold totalGram23 exceptionalCount23 severeCount23
  calc
    _ = ∑ i : Fin 23, (2*(∑ j, gram A i j)+549+32*(∑ j, exceptionalFlag23 A i j)+64*(∑ j, severeFlag23 A i j)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      norm_num
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hr i)

theorem order23_above_record_graded_budget {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3) (hlarge : 2^22*662671875 < score A) :
    2*totalGram23 A+32*exceptionalCount23 A+64*severeCount23 A ≤ 2086 := by
  have hf := order23_above_record_eighth_frobenius_cap hA hlarge
  have hp := gram23_graded_frobenius hA hm
  omega

theorem severeCount23_le_exceptionalCount23 (A : ZMatrix 23) : severeCount23 A ≤ exceptionalCount23 A := by
  unfold severeCount23 exceptionalCount23
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  unfold severeFlag23 exceptionalFlag23
  split
  · rename_i h
    have hh : i ≠ j ∧ gram A i j ≠ -1 ∧ gram A i j ≠ 3 := ⟨h.1,h.2.2.1,h.2.2.2.1⟩
    simp [hh]
  · split <;> norm_num

theorem order23_above_record_severe_count {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3) (hlarge : 2^22*662671875 < score A) :
    severeCount23 A ≤ 19 := by
  have hb := order23_above_record_graded_budget hA hm hlarge
  have hs := (order23_above_record_total_interval hA hlarge).1
  have hc := severeCount23_le_exceptionalCount23 A
  omega

end Hadamard
