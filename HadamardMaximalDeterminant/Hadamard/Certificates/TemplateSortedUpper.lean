module

public import Hadamard.Bounds.TemplateDeterminant
public import Hadamard.Certificates.TemplateAggregate
public import Hadamard.Certificates.PartitionSieve.Aggregate
public import Hadamard.Algebra.Divisibility
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Equality of ordered fiber-size lists determines the fiber sizes pointwise.
theorem labelCount23_ofFn_eq {b : ℕ} (f g : Fin 23 → Fin b)
    (h : List.ofFn (labelCount23 f) = List.ofFn (labelCount23 g)) :
    ∀ k, labelCount23 f k = labelCount23 g k := by
  intro k
  have he := congrArg (fun xs : List ℕ => xs[k.val]?) h
  simpa [List.getElem?_ofFn, k.isLt] using he

-- Each of the sixteen excluded partitions has a canonical label map with
-- the required fiber counts. Transport an arbitrary realization to it.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem excluded_sorted_template23 {p : List ℕ} (label : Fin 23 → Fin p.length)
    (hc : List.ofFn (labelCount23 label) = p) (hp : p ∈ excludedSizes23)
    {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = pureGram23 label) : False := by
  simp only [excludedSizes23, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp 
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_01) = [1, 1, 1, 1, 1, 1, 3, 3, 11] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_01 label
      (labelCount23_ofFn_eq labelR11_01 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (1 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_01 = gramR11_01)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_02) = [1, 1, 1, 1, 2, 2, 2, 4, 9] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_02 label
      (labelCount23_ofFn_eq labelR11_02 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (2 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_02 = gramR11_02)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_03) = [1, 1, 1, 1, 4, 5, 5, 5] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_03 label
      (labelCount23_ofFn_eq labelR11_03 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (3 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_03 = gramR11_03)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_04) = [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 6] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_04 label
      (labelCount23_ofFn_eq labelR11_04 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (4 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_04 = gramR11_04)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_05) = [1, 1, 1, 2, 2, 2, 2, 2, 5, 5] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_05 label
      (labelCount23_ofFn_eq labelR11_05 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (5 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_05 = gramR11_05)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_06) = [1, 1, 1, 2, 2, 2, 2, 3, 9] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_06 label
      (labelCount23_ofFn_eq labelR11_06 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (6 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_06 = gramR11_06)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_07) = [1, 1, 1, 2, 2, 2, 5, 9] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_07 label
      (labelCount23_ofFn_eq labelR11_07 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (7 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_07 = gramR11_07)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_08) = [1, 1, 1, 2, 3, 5, 5, 5] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_08 label
      (labelCount23_ofFn_eq labelR11_08 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (8 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_08 = gramR11_08)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_09) = [1, 1, 1, 2, 6, 6, 6] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_09 label
      (labelCount23_ofFn_eq labelR11_09 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (9 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_09 = gramR11_09)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_10) = [1, 1, 1, 3, 3, 3, 11] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_10 label
      (labelCount23_ofFn_eq labelR11_10 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (10 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_10 = gramR11_10)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_11) = [1, 1, 1, 4, 4, 4, 8] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_11 label
      (labelCount23_ofFn_eq labelR11_11 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (11 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_11 = gramR11_11)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_12) = [1, 1, 1, 5, 5, 5, 5] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_12 label
      (labelCount23_ofFn_eq labelR11_12 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (12 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_12 = gramR11_12)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_13) = [2, 2, 2, 3, 3, 3, 3, 5] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_13 label
      (labelCount23_ofFn_eq labelR11_13 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (13 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_13 = gramR11_13)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_14) = [2, 2, 2, 8, 9] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_14 label
      (labelCount23_ofFn_eq labelR11_14 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (14 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_14 = gramR11_14)
  · subst p
    have hcanon : List.ofFn (labelCount23 labelR11_15) = [2, 2, 5, 5, 9] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex labelR11_15 label
      (labelCount23_ofFn_eq labelR11_15 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (15 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 labelR11_15 = gramR11_15)
  · subst p
    have hcanon : List.ofFn (labelCount23 label5558) = [5, 5, 5, 8] := by
      decide +kernel
    obtain ⟨e, he⟩ := pureGram23_reindex label5558 label
      (labelCount23_ofFn_eq label5558 label (hcanon.trans hc.symm))
    apply excludedTemplates23_no_gram (0 : Fin 16) A hA hd e
    rw [hG, he]
    exact (rfl : pureGram23 label5558 = gram5558)

-- Upper bound for the entire sorted pure-template family. This theorem
-- does not assert that arbitrary Gram matrices have this form.
theorem sorted_pure_template23_upper (p : List ℕ) (label : Fin 23 → Fin p.length)
    (hc : List.ofFn (labelCount23 label) = p) (ho : OrderedParts 1 p)
    (hs : p.sum = 23) {A : ZMatrix 23} (hA : IsSign A)
    (hG : gram A = pureGram23 label) : score A ≤ 2779447296000000 := by
  by_contra hn
  have hd : A.det ≠ 0 := by
    intro hz
    simp [score, hz] at hn
  have hlen : p.length ≤ 23 := by
    rw [← hs]
    exact orderedParts_length_le_sum 1 p (by decide) ho
  have hmodel := pureGram23_det_formula label hlen
  rw [hc, ← hG, gram_det] at hmodel
  let d := score (differenceCore (n := 22) A)
  have hf : score A = 2^22*d := score_factor_two hA
  have hlarge : 662671875 < d := by omega
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  have hcast : ((A.det*A.det : ℤ) : ℚ) = (2^22*(d : ℚ))^2 := by
    rw [← ha, hf]
    push_cast
    ring
  have hp := sorted_partition23_square_sieve p d ho hs (hmodel.symm.trans hcast) hlarge
  exact excluded_sorted_template23 label hc hp hA hd hG

end Hadamard
