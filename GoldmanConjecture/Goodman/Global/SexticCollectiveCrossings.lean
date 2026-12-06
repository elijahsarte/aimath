module

public import Goodman.Global.SexticSumCrossings

@[expose] public section
noncomputable section

namespace Goodman

/-- AM-GM certificate for four deficits of total at most one. -/
theorem four_deficit_product_le (x y v w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : x+y+v+w ≤ 1) : x*y*v*w ≤ 1/256 := by
  have hxy : x*y ≤ (x+y)^2/4 := by nlinarith only [sq_nonneg (x-y)]
  have hvw : v*w ≤ (v+w)^2/4 := by nlinarith only [sq_nonneg (v-w)]
  have hsum : (x+y)*(v+w) ≤ 1/4 := by
    have h := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1+x+y+v+w by linarith only [hx,hy,hv,hw])
    nlinarith only [h,sq_nonneg (x+y-v-w)]
  have hsum0 : 0 ≤ (x+y)*(v+w) := mul_nonneg (add_nonneg hx hy) (add_nonneg hv hw)
  have hsq := mul_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ 1/4+(x+y)*(v+w) by linarith only [hsum0])
  calc
    x*y*v*w = (x*y)*(v*w) := by ring
    _ ≤ ((x+y)^2/4)*((v+w)^2/4) := mul_le_mul hxy hvw (mul_nonneg hv hw) (by positivity)
    _ ≤ 1/256 := by nlinarith only [hsq]

/-- Four real reciprocal factors with total at least three. -/
theorem sum_three_real_exterior_sextic_not_bivalent (u c d a b : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 2/3)
    (hc : c ≤ 1) (hd : d ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (hs : 3 ≤ c+d+a+b) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+(c : ℂ)*z)*(1+(d : ℂ)*z)*
      (1+(a : ℂ)*z)*(1+(b : ℂ)*z)) := by
  let q : ℝ → ℝ := fun x => (1+c*x)*(1+d*x)*(1+a*x)*(1+b*x)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+(c : ℂ)*(x : ℂ))*(1+(d : ℂ)*(x : ℂ))*
      (1+(a : ℂ)*(x : ℂ))*(1+(b : ℂ)*(x : ℂ)) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  have hc0 : 0 ≤ c := by linarith only [hs,hd,ha,hb]
  have hd0 : 0 ≤ d := by linarith only [hs,hc,ha,hb]
  have ha0 : 0 ≤ a := by linarith only [hs,hc,hd,hb]
  have hb0 : 0 ≤ b := by linarith only [hs,hc,hd,ha]
  have hdef := four_deficit_product_le (1-c) (1-d) (1-a) (1-b)
    (by linarith only [hc]) (by linarith only [hd]) (by linarith only [ha]) (by linarith only [hb]) (by linarith only [hs])
  have hneg : q (-1) ≤ 1/100 := by
    calc
      q (-1) = (1-c)*(1-d)*(1-a)*(1-b) := by dsimp only [q]; ring
      _ ≤ 1/256 := hdef
      _ ≤ 1/100 := by norm_num
  have hhalf : (1/16 : ℝ) ≤ q (-1/2) := by
    calc
      (1/16 : ℝ) = (1/2)*(1/2)*(1/2)*(1/2) := by norm_num
      _ ≤ (1-c/2)*(1-d/2)*(1-a/2)*(1-b/2) := real_four_product_mono _ _ _ _ _ _ _ _
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hc]) (by linarith only [hd]) (by linarith only [ha]) (by linarith only [hb])
      _ = q (-1/2) := by dsimp only [q]; ring
  have hpos : 1 ≤ q (5/6) := by
    calc
      (1 : ℝ) = 1*1*1*1 := by norm_num
      _ ≤ (1+5*c/6)*(1+5*d/6)*(1+5*a/6)*(1+5*b/6) := real_four_product_mono _ _ _ _ _ _ _ _
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hc0]) (by linarith only [hd0]) (by linarith only [ha0]) (by linarith only [hb0])
      _ = q (5/6) := by dsimp only [q]; ring
  exact real_late_small_boundary_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hpos

/-- Two conjugate pairs with combined reciprocal real part at least 19/10. -/
theorem sum_conjugate_exterior_sextic_not_bivalent (u a b A B : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 2/3)
    (ha : a ≤ 1) (hA : A ≤ 1) (hab : a^2 ≤ b) (hAB : A^2 ≤ B)
    (hb : b ≤ 1) (hB : B ≤ 1) (hs : 19/10 ≤ a+A) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2)) := by
  let q : ℝ → ℝ := fun x => (1+2*a*x+b*x^2)*(1+2*A*x+B*x^2)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+2*(a : ℂ)*(x : ℂ)+(b : ℂ)*(x : ℂ)^2)*
      (1+2*(A : ℂ)*(x : ℂ)+(B : ℂ)*(x : ℂ)^2) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  have ha0 : 9/10 ≤ a := by linarith only [hs,hA]
  have hA0 : 9/10 ≤ A := by linarith only [hs,ha]
  have hb0 : 0 ≤ b := (sq_nonneg a).trans hab
  have hB0 : 0 ≤ B := (sq_nonneg A).trans hAB
  have hneg0 : 0 ≤ 1-2*A+B := by nlinarith only [sq_nonneg (1-A),hAB]
  have hdef : (2*(1-a))*(2*(1-A)) ≤ 1/100 := by
    have hh := mul_nonneg (show 0 ≤ a+A-19/10 by linarith only [hs])
      (show 0 ≤ 21/10-a-A by linarith only [ha,hA])
    nlinarith only [hh,sq_nonneg (a-A)]
  have hneg : q (-1) ≤ 1/100 := by
    calc
      q (-1) = (1-2*a+b)*(1-2*A+B) := by dsimp only [q]; ring
      _ ≤ (2*(1-a))*(2*(1-A)) := mul_le_mul (by linarith only [hb]) (by linarith only [hB]) hneg0 (by linarith only [ha])
      _ ≤ 1/100 := hdef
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
  exact real_late_small_boundary_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hpos

end Goodman
end
end
