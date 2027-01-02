module

public import Hadamard.Bounds.VarianceEighthRecordGlobal
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Count ordered off-diagonal entries outside the pure Ehlich alphabet.
def exceptionalFlag23 (A : ZMatrix 23) (i j : Fin 23) : ℤ :=
  if i ≠ j ∧ gram A i j ≠ -1 ∧ gram A i j ≠ 3 then 1 else 0

def exceptionalCount23 (A : ZMatrix 23) : ℤ := ∑ i, ∑ j, exceptionalFlag23 A i j

theorem mod_four_exceptional_penalty (x : ℤ) (hm : x%4 = 3)
    (h1 : x ≠ -1) (h3 : x ≠ 3) : 2*x+35 ≤ x^2 := by
  have hh : x ≤ -5 ∨ 7 ≤ x := by omega
  rcases hh with hh | hh
  · have hp := mul_nonneg (show 0 ≤ -x-5 by omega) (show 0 ≤ 7-x by omega)
    nlinarith only [hp]
  · have hp := mul_nonneg (show 0 ≤ x-7 by omega) (show 0 ≤ x+5 by omega)
    nlinarith only [hp]

-- Each exceptional ordered entry costs at least 32 extra Frobenius units.
theorem gram23_exceptional_frobenius {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3) :
    2*totalGram23 A+12627+32*exceptionalCount23 A ≤ ∑ i, ∑ j, (gram A i j)^2 := by
  have hr (i : Fin 23) : 2*(∑ j, gram A i j)+549+32*(∑ j, exceptionalFlag23 A i j) ≤ ∑ j, (gram A i j)^2 := by
    have hp (j : Fin 23) : 2*gram A i j+3+(if i=j then 480 else 0 : ℤ)+32*exceptionalFlag23 A i j ≤ (gram A i j)^2 := by
      by_cases h : i=j
      · subst j
        rw [gram_diag hA]
        norm_num [exceptionalFlag23]
      · by_cases he : gram A i j ≠ -1 ∧ gram A i j ≠ 3
        · have hh := mod_four_exceptional_penalty (gram A i j) (hm i j) he.1 he.2
          simp [exceptionalFlag23,h,he]
          linarith only [hh]
        · simpa [exceptionalFlag23,h,he] using mod_four_energy (gram A i j) (hm i j)
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 23))) => hp j)
    have hs : 2*(∑ j, gram A i j)+69+480+32*(∑ j, exceptionalFlag23 A i j) ≤ ∑ j, (gram A i j)^2 := by
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hh
    omega
  unfold totalGram23 exceptionalCount23
  calc
    _ = ∑ i : Fin 23, (2*(∑ j, gram A i j)+549+32*(∑ j, exceptionalFlag23 A i j)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      norm_num
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hr i)

-- Couple the global energy cap to the total and exceptional count rather
-- than testing these constraints separately.
theorem order23_above_record_exceptional_budget {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3) (hlarge : 2^22*662671875 < score A) :
    2*totalGram23 A+32*exceptionalCount23 A ≤ 2086 := by
  have hf := order23_above_record_eighth_frobenius_cap hA hlarge
  have hp := gram23_exceptional_frobenius hA hm
  omega

theorem order23_above_record_exceptional_count {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3) (hlarge : 2^22*662671875 < score A) :
    exceptionalCount23 A ≤ 59 := by
  have hb := order23_above_record_exceptional_budget hA hm hlarge
  have hs := (order23_above_record_total_interval hA hlarge).1
  omega

end Hadamard
