module

public import Hadamard.Bounds.Spectral
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Polynomial certificate for the fourth-root tangent deficit.
theorem fourth_root_deficit23 (y : ℝ) (hy : 0 ≤ y) (hc : y ≤ 301/250) :
    (y^4-1)^2 ≤ (7116381998539801/1674222656250000 : ℝ)*(y^4-4*y+3) := by
  have hp : 0 ≤ y^5 + (801/250)*y^4 + (428601/62500)*y^3 +
      (191508901/15625000)*y^2 + (11306319409969/837111328125)*y +
      21788397939501/2232296875000 := by positivity
  have h := mul_nonneg (sub_nonneg.mpr hc) hp
  have hq := mul_nonneg (sq_nonneg (y-1)) h
  nlinarith only [hq]

-- Bound the product by applying AM-GM to fourth roots instead of square roots.
theorem variance23_fourth_small_spectrum (x : Fin 23 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 529)
    (hv : 858 ≤ ∑ i, (x i - 23)^2) (hu : ∀ i, x i ≤ 241/5) :
    (∏ i, x i) ≤ 23^23 * (1 - 27624673828125000/(23*289582005940581133))^92 := by
  let y : Fin 23 → ℝ := fun i => Real.sqrt (Real.sqrt (x i / 23))
  have hy (i : Fin 23) : 0 ≤ y i := Real.sqrt_nonneg _
  have hsq (i : Fin 23) : x i = 23 * (y i)^4 := by
    have h1 : (y i)^2 = Real.sqrt (x i/23) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 := Real.sq_sqrt (div_nonneg (hx i) (by norm_num : (0 : ℝ) ≤ 23))
    calc
      x i = 23 * (Real.sqrt (x i/23))^2 := by rw [h2]; ring
      _ = 23 * (y i)^4 := by rw [← h1]; ring
  have hcap (i : Fin 23) : y i ≤ 301/250 := by
    by_contra hn
    have hp : (301/250 : ℝ)^4 < (y i)^4 :=
      pow_lt_pow_left₀ (lt_of_not_ge hn) (by norm_num) (by decide)
    have h := hsq i
    have h' := hu i
    linarith only [hp,h,h']
  have hpoint (i : Fin 23) : (x i-23)^2 ≤
      (529*(7116381998539801/1674222656250000) : ℝ)*((y i)^4-4*y i+3) := by
    have h := mul_le_mul_of_nonneg_left (fourth_root_deficit23 (y i) (hy i) (hcap i)) (by norm_num : (0 : ℝ) ≤ 529)
    rw [hsq i]
    nlinarith only [h]
  have hvar : 858 ≤ (529*(7116381998539801/1674222656250000) : ℝ) * (∑ i, ((y i)^4-4*y i+3)) := by
    refine le_trans hv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hpoint i)
  have hysq : (∑ i, (y i)^4) = 23 := by
    have h : (∑ i, x i) = 23 * ∑ i, (y i)^4 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hsq i)
    linarith only [h, hs]
  have hsum : (∑ i, ((y i)^4-4*y i+3)) = 92-4*(∑ i, y i) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hysq]
    norm_num
    ring
  have hmean : (∑ i, y i)/23 ≤ 1-27624673828125000/(23*289582005940581133) := by
    linarith only [hvar, hsum]
  have hm0 : 0 ≤ (∑ i, y i)/23 := div_nonneg (Finset.sum_nonneg (fun i _ => hy i)) (by norm_num)
  have hp : (∏ i, y i) ≤ (1-27624673828125000/(23*289582005940581133))^23 :=
    le_trans (spectral_product_bound (by decide : 0 < 23) y hy)
      (pow_le_pow_left₀ hm0 hmean 23)
  have hp4 := pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => hy i)) hp 4
  have hprod : (∏ i, x i) = 23^23 * (∏ i, y i)^4 := by
    calc
      _ = ∏ i, (23 * (y i)^4) := Finset.prod_congr rfl (fun i _ => hsq i)
      _ = _ := by
        have h4 (z : ℝ) : z^4 = (z^2)^2 := by ring
        simp only [h4, pow_two, Finset.prod_mul_distrib]
        norm_num
  rw [hprod]
  calc
    _ ≤ (23 : ℝ)^23 * ((1-27624673828125000/(23*289582005940581133))^23)^4 :=
      mul_le_mul_of_nonneg_left hp4 (by positivity)
    _ = _ := by ring

-- One large eigenvalue can be attenuated before AM-GM, without sorting.
theorem variance23_fourth_large_spectrum (x : Fin 23 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 529)
    (j : Fin 23) (hj : 241/5 ≤ x j) : (∏ i, x i) ≤ (241/5)*(1202/55)^22 := by
  let w : Fin 23 → ℝ := fun i => if i=j then 1202/2651 else 1
  let z : Fin 23 → ℝ := fun i => w i * x i
  have hz (i : Fin 23) : 0 ≤ z i := by
    change 0 ≤ w i * x i
    apply mul_nonneg _ (hx i)
    unfold w
    split <;> norm_num
  have hsum : (∑ i, z i) = 529 - (1449/2651)*x j := by
    calc
      _ = ∑ i, (x i - (if i=j then (1449/2651)*x j else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=j
        · subst i; simp [z,w]; ring
        · simp [z,w,h]
      _ = _ := by simp [Finset.sum_sub_distrib, hs]
  have hm : (∑ i, z i)/23 ≤ 1202/55 := by linarith only [hsum,hj]
  have hm0 : 0 ≤ (∑ i, z i)/23 := div_nonneg (Finset.sum_nonneg (fun i _ => hz i)) (by norm_num)
  have hp := le_trans (spectral_product_bound (by decide : 0 < 23) z hz) (pow_le_pow_left₀ hm0 hm 23)
  have hw : (∏ i, w i) = 1202/2651 := by
    rw [Finset.prod_eq_single j]
    · simp [w]
    · intro i _ hi
      simp [w,hi]
    · simp
  change (∏ i, w i * x i) ≤ (1202/55)^23 at hp
  rw [Finset.prod_mul_distrib, hw] at hp
  have h : (∏ i, x i) ≤ (2651/1202)*((1202/55)^23) := by linarith only [hp]
  calc
    _ ≤ _ := h
    _ = _ := by norm_num

-- Both cases are exact rational inequalities.
theorem variance23_fourth_product_ceiling (x : Fin 23 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 529)
    (hv : 858 ≤ ∑ i, (x i-23)^2) :
    (∏ i, x i) < ((2^22*899868108 : ℕ) : ℝ)^2 := by
  by_cases h : ∀ i, x i ≤ 241/5
  · exact lt_of_le_of_lt (variance23_fourth_small_spectrum x hx hs hv h) (by norm_num)
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact lt_of_le_of_lt (variance23_fourth_large_spectrum x hx hs j hj.le) (by norm_num)

end Hadamard
