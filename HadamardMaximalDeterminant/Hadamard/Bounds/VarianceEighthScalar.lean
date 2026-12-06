module

public import Hadamard.Bounds.Spectral
@[expose] public section

namespace Hadamard
set_option maxHeartbeats 8000000
open scoped BigOperators

-- Polynomial certificate for the eighth-root tangent deficit.
theorem eighth_root_deficit23 (y : ℝ) (hy : 0 ≤ y) (hc : y ≤ 5503/5000) :
    (y^8-1)^2 ≤ (801702021368925971811929621845801574792183972313633969/209973086748269575859269140625000000000000000000000000 : ℝ)*(y^8-8*y+7) := by
  have hp : 0 ≤ (1)*y^13 +
      (15503/5000)*y^12 +
      (160313009/25000000)*y^11 +
      (1382202488527/125000000000)*y^10 +
      (10731260294364081/625000000000000)*y^9 +
      (77804125399885537743/3125000000000000000)*y^8 +
      (537531102075570114199729/15625000000000000000000)*y^7 +
      (3583033654721862338441108687/78125000000000000000000000)*y^6 +
      (1126684372253730291857760731399936876162225331343323/20997308674826957585926914062500000000000000000000)*y^5 +
      (2411344535755264220743654041969220421891416810427469/41994617349653915171853828125000000000000000000000)*y^4 +
      (595719417494789448530644251527210762864595739542073/10498654337413478792963457031250000000000000000000)*y^3 +
      (429842403176507190289835973589350280520269821181823/8398923469930783034370765625000000000000000000000)*y^2 +
      (844852287680177420934299612595696509455430426824969/20997308674826957585926914062500000000000000000000)*y +
      (981635664698203203129972417280685266862672688750761/41994617349653915171853828125000000000000000000000) := by positivity
  have h := mul_nonneg (sub_nonneg.mpr hc) hp
  have hq := mul_nonneg (sq_nonneg (y-1)) h
  nlinarith only [hq]

-- Bound the product by applying AM-GM to eighth roots using three successive square roots.
theorem variance23_eighth_small_spectrum (x : Fin 23 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 529)
    (hv : 842 ≤ ∑ i, (x i - 23)^2) (hu : ∀ i, x i ≤ 99/2) :
    (∏ i, x i) ≤ 23^23 * (1 - 521/(23*10000))^184 := by
  let y : Fin 23 → ℝ := fun i => Real.sqrt (Real.sqrt (Real.sqrt (x i / 23)))
  have hy (i : Fin 23) : 0 ≤ y i := Real.sqrt_nonneg _
  have hsq (i : Fin 23) : x i = 23 * (y i)^8 := by
    have h1 : (y i)^2 = Real.sqrt (Real.sqrt (x i/23)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 := Real.sq_sqrt (Real.sqrt_nonneg (x i/23))
    have h3 := Real.sq_sqrt (div_nonneg (hx i) (by norm_num : (0 : ℝ) ≤ 23))
    calc
      x i = 23 * (Real.sqrt (x i/23))^2 := by rw [h3]; ring
      _ = 23 * (Real.sqrt (Real.sqrt (x i/23)))^4 := by
        rw [show (Real.sqrt (Real.sqrt (x i/23)))^4 = ((Real.sqrt (Real.sqrt (x i/23)))^2)^2 by ring, h2]
      _ = 23 * (y i)^8 := by rw [← h1]; ring
  have hcap (i : Fin 23) : y i ≤ 5503/5000 := by
    by_contra hn
    have hp : (5503/5000 : ℝ)^8 < (y i)^8 :=
      pow_lt_pow_left₀ (lt_of_not_ge hn) (by norm_num) (by decide)
    have h := hsq i
    have h' := hu i
    linarith only [hp,h,h']
  have hpoint (i : Fin 23) : (x i-23)^2 ≤
      (529*(801702021368925971811929621845801574792183972313633969/209973086748269575859269140625000000000000000000000000) : ℝ)*((y i)^8-8*y i+7) := by
    have h := mul_le_mul_of_nonneg_left (eighth_root_deficit23 (y i) (hy i) (hcap i)) (by norm_num : (0 : ℝ) ≤ 529)
    rw [hsq i]
    nlinarith only [h]
  have hvar : 842 ≤ (529*(801702021368925971811929621845801574792183972313633969/209973086748269575859269140625000000000000000000000000) : ℝ) * (∑ i, ((y i)^8-8*y i+7)) := by
    refine le_trans hv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hpoint i)
  have hysq : (∑ i, (y i)^8) = 23 := by
    have h : (∑ i, x i) = 23 * ∑ i, (y i)^8 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hsq i)
    linarith only [h, hs]
  have hsum : (∑ i, ((y i)^8-8*y i+7)) = 184-8*(∑ i, y i) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hysq]
    norm_num
    ring
  have hmean : (∑ i, y i)/23 ≤ 1-521/(23*10000) := by
    linarith only [hvar, hsum]
  have hm0 : 0 ≤ (∑ i, y i)/23 := div_nonneg (Finset.sum_nonneg (fun i _ => hy i)) (by norm_num)
  have hp : (∏ i, y i) ≤ (1-521/(23*10000))^23 :=
    le_trans (spectral_product_bound (by decide : 0 < 23) y hy)
      (pow_le_pow_left₀ hm0 hmean 23)
  have hp4 := pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => hy i)) hp 8
  have hprod : (∏ i, x i) = 23^23 * (∏ i, y i)^8 := by
    calc
      _ = ∏ i, (23 * (y i)^8) := Finset.prod_congr rfl (fun i _ => hsq i)
      _ = _ := by
        have h4 (z : ℝ) : z^8 = ((z^2)^2)^2 := by ring
        simp only [h4, pow_two, Finset.prod_mul_distrib]
        norm_num
  rw [hprod]
  calc
    _ ≤ (23 : ℝ)^23 * ((1-521/(23*10000))^23)^8 :=
      mul_le_mul_of_nonneg_left hp4 (by positivity)
    _ = _ := by ring

-- One large eigenvalue can be attenuated before AM-GM, without sorting.
theorem variance23_eighth_large_spectrum (x : Fin 23 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 529)
    (j : Fin 23) (hj : 99/2 ≤ x j) : (∏ i, x i) ≤ (99/2)*(959/44)^22 := by
  let w : Fin 23 → ℝ := fun i => if i=j then 959/2178 else 1
  let z : Fin 23 → ℝ := fun i => w i * x i
  have hz (i : Fin 23) : 0 ≤ z i := by
    change 0 ≤ w i * x i
    apply mul_nonneg _ (hx i)
    unfold w
    split <;> norm_num
  have hsum : (∑ i, z i) = 529 - (1219/2178)*x j := by
    calc
      _ = ∑ i, (x i - (if i=j then (1219/2178)*x j else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=j
        · subst i; simp [z,w]; ring
        · simp [z,w,h]
      _ = _ := by simp [Finset.sum_sub_distrib, hs]
  have hm : (∑ i, z i)/23 ≤ 959/44 := by linarith only [hsum,hj]
  have hm0 : 0 ≤ (∑ i, z i)/23 := div_nonneg (Finset.sum_nonneg (fun i _ => hz i)) (by norm_num)
  have hp := le_trans (spectral_product_bound (by decide : 0 < 23) z hz) (pow_le_pow_left₀ hm0 hm 23)
  have hw : (∏ i, w i) = 959/2178 := by
    rw [Finset.prod_eq_single j]
    · simp [w]
    · intro i _ hi
      simp [w,hi]
    · simp
  change (∏ i, w i * x i) ≤ (959/44)^23 at hp
  rw [Finset.prod_mul_distrib, hw] at hp
  have h : (∏ i, x i) ≤ (2178/959)*((959/44)^23) := by linarith only [hp]
  calc
    _ ≤ _ := h
    _ = _ := by norm_num

-- Both cases are exact rational inequalities.
theorem variance23_eighth_product_ceiling (x : Fin 23 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 529)
    (hv : 842 ≤ ∑ i, (x i-23)^2) :
    (∏ i, x i) < ((2^22*884439097 : ℕ) : ℝ)^2 := by
  by_cases h : ∀ i, x i ≤ 99/2
  · exact lt_of_le_of_lt (variance23_eighth_small_spectrum x hx hs hv h) (by norm_num)
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact lt_of_le_of_lt (variance23_eighth_large_spectrum x hx hs j hj.le) (by norm_num)

end Hadamard
