module

public import Goodman.Global.SexticConjugateRatio

@[expose] public section
noncomputable section

namespace Goodman

/-- Positive-denominator deficit fraction used in the reciprocal estimates. -/
def deficitFraction (c x : ℝ) : ℝ := x/(c+x)

theorem deficit_fraction_nonneg (c x : ℝ) (hc : 0 < c) (hx : 0 ≤ x) :
    0 ≤ deficitFraction c x := div_nonneg hx (by linarith only [hc,hx])

/-- A two-variable balancing identity, valid for every positive denominator shift. -/
theorem deficit_fraction_pair (c x y : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    deficitFraction c x * deficitFraction c y ≤ deficitFraction (2*c) (x+y)^2 := by
  have hcx : 0 < c+x := by linarith only [hc,hx]
  have hcy : 0 < c+y := by linarith only [hc,hy]
  have hs : 0 < 2*c+(x+y) := by linarith only [hc,hx,hy]
  have hg := mul_nonneg (mul_nonneg (le_of_lt hc) (show 0 ≤ c+x+y by linarith only [hc,hx,hy])) (sq_nonneg (x-y))
  unfold deficitFraction
  rw [div_mul_div_comm, div_pow]
  apply (div_le_div_iff₀ (mul_pos hcx hcy) (pow_pos hs 2)).2
  nlinarith only [hg]

/-- Increasing the deficit increases its fraction. -/
theorem deficit_fraction_mono (c x y : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    deficitFraction c x ≤ deficitFraction c y := by
  unfold deficitFraction
  apply (div_le_div_iff₀ (show 0 < c+x by linarith only [hc,hx])
    (show 0 < c+y by linarith only [hc,hx,hxy])).2
  nlinarith only [mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hxy)]

/-- Four deficits are maximized by equal redistribution at fixed total. -/
theorem deficit_fraction_four (c x y z w : ℝ) (hc : 0 < c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    deficitFraction c x * deficitFraction c y * deficitFraction c z * deficitFraction c w ≤
      deficitFraction (4*c) ((x+y)+(z+w))^4 := by
  have hxy := deficit_fraction_pair c x y hc hx hy
  have hzw := deficit_fraction_pair c z w hc hz hw
  have h := deficit_fraction_pair (2*c) (x+y) (z+w) (by linarith only [hc])
    (add_nonneg hx hy) (add_nonneg hz hw)
  have h1 := mul_nonneg (deficit_fraction_nonneg c z hc hz) (deficit_fraction_nonneg c w hc hw)
  have h2 := sq_nonneg (deficitFraction (2*c) (x+y))
  have h3 := mul_nonneg (deficit_fraction_nonneg (2*c) (x+y) (by linarith only [hc]) (add_nonneg hx hy))
    (deficit_fraction_nonneg (2*c) (z+w) (by linarith only [hc]) (add_nonneg hz hw))
  have h4 := mul_le_mul hxy hzw h1 h2
  have h5 := mul_le_mul h h h3 (h3.trans h)
  calc
    _ = (deficitFraction c x*deficitFraction c y)*(deficitFraction c z*deficitFraction c w) := by ring
    _ ≤ deficitFraction (2*c) (x+y)^2 * deficitFraction (2*c) (z+w)^2 := h4
    _ = (deficitFraction (2*c) (x+y)*deficitFraction (2*c) (z+w))^2 := by ring
    _ ≤ deficitFraction (2*(2*c)) ((x+y)+(z+w))^2 * deficitFraction (2*(2*c)) ((x+y)+(z+w))^2 := by
      calc
        _ = (deficitFraction (2*c) (x+y)*deficitFraction (2*c) (z+w)) *
            (deficitFraction (2*c) (x+y)*deficitFraction (2*c) (z+w)) := by ring
        _ ≤ _ := h5
    _ = deficitFraction (4*c) ((x+y)+(z+w))^4 := by
      rw [show 2*(2*c) = 4*c by ring]
      ring

/-- For total reciprocal deficit at most one half the product of the four
squared-norm ratio majorants is at most 16/81. -/
theorem four_reciprocal_deficit_ratio (x y z w : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hs : (x+y)+(z+w) ≤ 1/2) :
    (2*x)/(1/4+x) * ((2*y)/(1/4+y)) * ((2*z)/(1/4+z)) * ((2*w)/(1/4+w)) ≤ 16/81 := by
  have h := deficit_fraction_four (1/4) x y z w (by norm_num) hx hy hz hw
  rw [show 4*(1/4 : ℝ) = 1 by norm_num] at h
  have hm := deficit_fraction_mono 1 ((x+y)+(z+w)) (1/2) (by norm_num)
    (add_nonneg (add_nonneg hx hy) (add_nonneg hz hw)) hs
  have hn := deficit_fraction_nonneg 1 ((x+y)+(z+w)) (by norm_num)
    (add_nonneg (add_nonneg hx hy) (add_nonneg hz hw))
  have he : deficitFraction 1 (1/2) = 1/3 := by norm_num [deficitFraction]
  rw [he] at hm
  have hsq := mul_le_mul hm hm hn (by norm_num : 0 ≤ (1/3 : ℝ))
  have hsq0 := mul_nonneg hn hn
  have hfour := mul_le_mul hsq hsq hsq0 (by norm_num : 0 ≤ (1/3 : ℝ)*(1/3))
  have hf : deficitFraction 1 ((x+y)+(z+w))^4 ≤ 1/81 := by nlinarith only [hfour]
  calc
    _ = 16*(deficitFraction (1/4) x*deficitFraction (1/4) y*deficitFraction (1/4) z*deficitFraction (1/4) w) := by
      unfold deficitFraction
      ring
    _ ≤ 16*deficitFraction 1 ((x+y)+(z+w))^4 := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 16/81 := by linarith only [hf]

end Goodman
end
end
