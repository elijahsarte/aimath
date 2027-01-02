module

public import Goodman.Global.SexticCollectiveCrossings

@[expose] public section
noncomputable section

namespace Goodman

/-- A conjugate quadratic ratio is bounded by its unit-modulus endpoint. -/
theorem conjugate_deficit_ratio (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    1-2*a+b ≤ (2*(1-a))/(1/4+(1-a))*(1-a+b/4) := by
  have hx : 0 ≤ 1-a := by linarith only [ha]
  have hd : 0 < 1/4+(1-a) := by linarith only [hx]
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have hh := mul_nonneg (show 0 ≤ 1-b by linarith only [hb])
    (show 0 ≤ 1/4+(1-a)/2 by linarith only [hx])
  nlinarith only [hh]

/-- Product ratio for a pair of deficits with total at most 7/50. -/
theorem conjugate_deficit_pair_ratio (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y ≤ 7/50) :
    (2*x)/(1/4+x)*((2*y)/(1/4+y)) ≤ 1/5 := by
  have hxpos : 0 < 1/4+x := by linarith only [hx]
  have hypos : 0 < 1/4+y := by linarith only [hy]
  have hmul := mul_nonneg (sub_nonneg.mpr hs) (add_nonneg hx hy)
  have hxy : 4*x*y ≤ (7/50)*(x+y) := by nlinarith only [hmul,sq_nonneg (x-y)]
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hxpos hypos)]
  nlinarith only [hxy,hs]

/-- Two conjugate pairs with combined reciprocal real part at least 93/50. -/
theorem sum_conjugate_ratio_exterior_sextic_not_bivalent (u a b A B : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 2/3)
    (ha : a ≤ 1) (hA : A ≤ 1) (hab : a^2 ≤ b) (hAB : A^2 ≤ B)
    (hb : b ≤ 1) (hB : B ≤ 1) (hs : 93/50 ≤ a+A) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2)) := by
  let q : ℝ → ℝ := fun x => (1+2*a*x+b*x^2)*(1+2*A*x+B*x^2)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+2*(a : ℂ)*(x : ℂ)+(b : ℂ)*(x : ℂ)^2)*
      (1+2*(A : ℂ)*(x : ℂ)+(B : ℂ)*(x : ℂ)^2) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  have ha0 : 43/50 ≤ a := by linarith only [hs,hA]
  have hA0 : 43/50 ≤ A := by linarith only [hs,ha]
  have hb0 : 0 ≤ b := (sq_nonneg a).trans hab
  have hB0 : 0 ≤ B := (sq_nonneg A).trans hAB
  have haNeg : 0 ≤ 1-2*a+b := by nlinarith only [sq_nonneg (1-a),hab]
  have hANeg : 0 ≤ 1-2*A+B := by nlinarith only [sq_nonneg (1-A),hAB]
  have hx : 0 ≤ 1-a := by linarith only [ha]
  have hy : 0 ≤ 1-A := by linarith only [hA]
  have hxy : (1-a)+(1-A) ≤ 7/50 := by linarith only [hs]
  have hdef : (1-a)*(1-A) ≤ 49/10000 := by
    have hh := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 7/50+(1-a)+(1-A) by linarith only [hx,hy])
    nlinarith only [hh,sq_nonneg (a-A)]
  have hneg : q (-1) ≤ 1/16 := by
    calc
      q (-1) = (1-2*a+b)*(1-2*A+B) := by dsimp only [q]; ring
      _ ≤ (2*(1-a))*(2*(1-A)) := mul_le_mul (by linarith only [hb]) (by linarith only [hB]) hANeg (mul_nonneg (by norm_num) hx)
      _ ≤ 1/16 := by nlinarith only [hdef]
  have haHalf : (1/4 : ℝ) ≤ 1-a+b/4 := by
    have hh := mul_nonneg (show 0 ≤ 1-a by linarith only [ha]) (show 0 ≤ 3-a by linarith only [ha])
    nlinarith only [hh,hab]
  have hAHalf : (1/4 : ℝ) ≤ 1-A+B/4 := by
    have hh := mul_nonneg (show 0 ≤ 1-A by linarith only [hA]) (show 0 ≤ 3-A by linarith only [hA])
    nlinarith only [hh,hAB]
  have hhalf : (1/16 : ℝ) ≤ q (-1/2) := by
    calc
      (1/16 : ℝ) = (1/4)*(1/4) := by norm_num
      _ ≤ (1-a+b/4)*(1-A+B/4) := mul_le_mul haHalf hAHalf (by norm_num) (by linarith only [haHalf])
      _ = q (-1/2) := by dsimp only [q]; ring
  have hpos : 1 ≤ q (5/6) := by
    calc
      (1 : ℝ) = 1*1 := by norm_num
      _ ≤ (1+5*a/3+25*b/36)*(1+5*A/3+25*B/36) := mul_le_mul
        (by linarith only [ha0,hb0]) (by linarith only [hA0,hB0]) (by norm_num) (by linarith only [ha0,hb0])
      _ = q (5/6) := by dsimp only [q]; ring
  have hra := conjugate_deficit_ratio a b ha hb
  have hrA := conjugate_deficit_ratio A B hA hB
  have hrat := conjugate_deficit_pair_ratio (1-a) (1-A) hx hy hxy
  have hratio : q (-1) ≤ 1/5*q (-1/2) := by
    calc
      q (-1) = (1-2*a+b)*(1-2*A+B) := by dsimp only [q]; ring
      _ ≤ ((2*(1-a))/(1/4+(1-a))*(1-a+b/4))*
          ((2*(1-A))/(1/4+(1-A))*(1-A+B/4)) := mul_le_mul hra hrA hANeg
            (haNeg.trans hra)
      _ = ((2*(1-a))/(1/4+(1-a))*((2*(1-A))/(1/4+(1-A))))*
          ((1-a+b/4)*(1-A+B/4)) := by ring
      _ ≤ 1/5*((1-a+b/4)*(1-A+B/4)) := mul_le_mul_of_nonneg_right hrat
        (mul_nonneg (by linarith only [haHalf]) (by linarith only [hAHalf]))
      _ = 1/5*q (-1/2) := by dsimp only [q]; ring
  exact real_late_factor_ratio_samples_not_bivalent _ q hq u hu0 hu1 hreal hneg
    (by linarith only [hhalf]) hratio hpos

end Goodman
end
end
