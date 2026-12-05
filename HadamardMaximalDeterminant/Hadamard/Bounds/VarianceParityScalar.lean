module

public import Hadamard.Bounds.Spectral
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- A bounded spectrum loses product through the variance of its square roots.
theorem variance23_parity_small_spectrum (x : Fin 23 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 529)
    (hv : 906 ≤ ∑ i, (x i - 23)^2) (hu : ∀ i, x i ≤ 447/10) :
    (∏ i, x i) ≤ 23^23 * (1 - 18120000/(23*121374289))^46 := by
  let y : Fin 23 → ℝ := fun i => Real.sqrt (x i / 23)
  have hy (i : Fin 23) : 0 ≤ y i := Real.sqrt_nonneg _
  have hsq (i : Fin 23) : x i = 23 * (y i)^2 := by
    change x i = 23 * (Real.sqrt (x i / 23))^2
    rw [Real.sq_sqrt (div_nonneg (hx i) (by norm_num))]
    ring
  have hcap (i : Fin 23) : y i ≤ 279/200 := by
    have h := hsq i
    have h' := hu i
    by_contra hn
    have hp := mul_pos (show 0 < y i - 279/200 by linarith) (show 0 < y i + 279/200 by linarith [hy i])
    nlinarith only [h, h', hp]
  have hpoint (i : Fin 23) : (x i-23)^2 ≤ (529*(479/200)^2) * (y i-1)^2 := by
    have h1 : (y i+1)^2 ≤ ((479/200)^2 : ℝ) := by
      have hp := mul_nonneg (show 0 ≤ 479/200-(y i+1) by linarith [hcap i])
        (show 0 ≤ 479/200+(y i+1) by linarith [hy i])
      nlinarith only [hp]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (y i-1))
    rw [hsq i]
    nlinarith only [h2]
  have hvar : 906 ≤ (529*(479/200)^2 : ℝ) * (∑ i, (y i-1)^2) := by
    refine le_trans hv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hpoint i)
  have hysq : (∑ i, (y i)^2) = 23 := by
    have h : (∑ i, x i) = 23 * ∑ i, (y i)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hsq i)
    linarith only [h, hs]
  have hsum : (∑ i, (y i-1)^2) = 46-2*(∑ i, y i) := by
    calc
      _ = ∑ i, ((y i)^2 - 2*y i + 1) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hysq]
        norm_num
        ring
  have hmean : (∑ i, y i)/23 ≤ 1-18120000/(23*121374289) := by linarith only [hvar, hsum]
  have hm0 : 0 ≤ (∑ i, y i)/23 := div_nonneg (Finset.sum_nonneg (fun i _ => hy i)) (by norm_num)
  have hp : (∏ i, y i) ≤ (1-18120000/(23*121374289))^23 :=
    le_trans (spectral_product_bound (by decide : 0 < 23) y hy)
      (pow_le_pow_left₀ hm0 hmean 23)
  have hp2 := pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => hy i)) hp 2
  have hprod : (∏ i, x i) = 23^23 * (∏ i, y i)^2 := by
    calc
      _ = ∏ i, (23 * (y i)^2) := Finset.prod_congr rfl (fun i _ => hsq i)
      _ = _ := by
        simp only [pow_two, Finset.prod_mul_distrib]
        norm_num
  rw [hprod]
  calc
    _ ≤ (23 : ℝ)^23 * ((1-18120000/(23*121374289))^23)^2 :=
      mul_le_mul_of_nonneg_left hp2 (by positivity)
    _ = _ := by ring

-- One large eigenvalue can be attenuated before AM-GM, without sorting.
theorem variance23_parity_large_spectrum (x : Fin 23 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 529)
    (j : Fin 23) (hj : 447/10 ≤ x j) : (∏ i, x i) ≤ (447/10)*(4843/220)^22 := by
  let w : Fin 23 → ℝ := fun i => if i=j then 4843/9834 else 1
  let z : Fin 23 → ℝ := fun i => w i * x i
  have hz (i : Fin 23) : 0 ≤ z i := by
    change 0 ≤ w i * x i
    apply mul_nonneg _ (hx i)
    unfold w
    split <;> norm_num
  have hsum : (∑ i, z i) = 529 - (4991/9834)*x j := by
    calc
      _ = ∑ i, (x i - (if i=j then (4991/9834)*x j else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=j
        · subst i; simp [z,w]; ring
        · simp [z,w,h]
      _ = _ := by simp [Finset.sum_sub_distrib, hs]
  have hm : (∑ i, z i)/23 ≤ 4843/220 := by linarith only [hsum,hj]
  have hm0 : 0 ≤ (∑ i, z i)/23 := div_nonneg (Finset.sum_nonneg (fun i _ => hz i)) (by norm_num)
  have hp := le_trans (spectral_product_bound (by decide : 0 < 23) z hz) (pow_le_pow_left₀ hm0 hm 23)
  have hw : (∏ i, w i) = 4843/9834 := by
    rw [Finset.prod_eq_single j]
    · simp [w]
    · intro i _ hi
      simp [w,hi]
    · simp
  change (∏ i, w i * x i) ≤ (4843/220)^23 at hp
  rw [Finset.prod_mul_distrib, hw] at hp
  have h : (∏ i, x i) ≤ (9834/4843)*((4843/220)^23) := by linarith only [hp]
  calc
    _ ≤ _ := h
    _ = _ := by norm_num

-- Exact rational ceiling. No floating-point inequality enters the proof.
theorem variance23_parity_product_ceiling (x : Fin 23 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 529)
    (hv : 906 ≤ ∑ i, (x i-23)^2) :
    (∏ i, x i) < ((2^22*937913819 : ℕ) : ℝ)^2 := by
  by_cases h : ∀ i, x i ≤ 447/10
  · exact lt_of_le_of_lt (variance23_parity_small_spectrum x hx hs hv h) (by norm_num)
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact lt_of_le_of_lt (variance23_parity_large_spectrum x hx hs j hj.le) (by norm_num)

end Hadamard
