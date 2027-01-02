module

public import Goodman.Global.LateExteriorCrossings

@[expose] public section
noncomputable section

namespace Goodman

/-- A small boundary product suffices for the certified late crossing criterion. -/
theorem real_late_small_boundary_not_bivalent (f : ℂ → ℂ) (q : ℝ → ℝ)
    (hq : Continuous q) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 2/3)
    (hreal : ∀ x : ℝ, f (x : ℂ) = ((x*(x-u)*q x : ℝ) : ℂ))
    (ha : q (-1) ≤ 1/100) (hb : 1/16 ≤ q (-1/2)) (hc : 1 ≤ q (5/6)) :
    ¬ AtMostValent 2 f := by
  exact real_late_factor_ratio_samples_not_bivalent f q hq u hu0 hu1 hreal
    (by linarith only [ha]) (by linarith only [hb]) (by linarith only [ha,hb]) hc

/-- Two nonnegative deficits with small total have small product. -/
theorem pair_deficit_product_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y ≤ 1/2) : x*y ≤ 1/16 := by
  have hh := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1/2+x+y by linarith only [hx,hy])
  nlinarith only [hh,sq_nonneg (x-y)]

/-- Three nonnegative deficits of total at most one half have product at most 1/216. -/
theorem triple_deficit_product_le (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hs : x+y+t ≤ 1/2) : x*y*t ≤ 1/216 := by
  let s := x+y
  have hs0 : 0 ≤ s := add_nonneg hx hy
  have hs1 : t ≤ 1/2-s := by dsimp only [s]; linarith only [hs]
  have hxy : x*y ≤ s^2/4 := by dsimp only [s]; nlinarith only [sq_nonneg (x-y)]
  have hcert := mul_nonneg (sq_nonneg (s-1/3)) (show 0 ≤ s+1/6 by linarith only [hs0])
  calc
    x*y*t ≤ (s^2/4)*t := mul_le_mul_of_nonneg_right hxy ht
    _ ≤ (s^2/4)*(1/2-s) := mul_le_mul_of_nonneg_left hs1 (by positivity)
    _ ≤ 1/216 := by nlinarith only [hcert]

/-- Four real reciprocal roots with sufficiently large sum, even if one is near 1/2. -/
theorem sum_separated_exterior_sextic_not_bivalent (u c d a b : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 2/3)
    (hc : c ≤ 1) (hd : d ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (hs : 7/2 ≤ c+d+a+b) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+(c : ℂ)*z)*(1+(d : ℂ)*z)*
      (1+(a : ℂ)*z)*(1+(b : ℂ)*z)) := by
  let q : ℝ → ℝ := fun x => (1+c*x)*(1+d*x)*(1+a*x)*(1+b*x)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+(c : ℂ)*(x : ℂ))*(1+(d : ℂ)*(x : ℂ))*
      (1+(a : ℂ)*(x : ℂ))*(1+(b : ℂ)*(x : ℂ)) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  have hc0 : 1/2 ≤ c := by linarith only [hs,hd,ha,hb]
  have hd0 : 1/2 ≤ d := by linarith only [hs,hc,ha,hb]
  have ha0 : 1/2 ≤ a := by linarith only [hs,hc,hd,hb]
  have hb0 : 1/2 ≤ b := by linarith only [hs,hc,hd,ha]
  have hcd := pair_deficit_product_le (1-c) (1-d) (by linarith only [hc]) (by linarith only [hd]) (by linarith only [hs,ha,hb])
  have hab := pair_deficit_product_le (1-a) (1-b) (by linarith only [ha]) (by linarith only [hb]) (by linarith only [hs,hc,hd])
  have hneg : q (-1) ≤ 1/100 := by
    calc
      q (-1) = ((1-c)*(1-d))*((1-a)*(1-b)) := by dsimp only [q]; ring
      _ ≤ (1/16 : ℝ)*(1/16) := mul_le_mul hcd hab
        (mul_nonneg (by linarith only [ha]) (by linarith only [hb])) (by norm_num)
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

/-- Two real factors plus one conjugate pair, with a collective reciprocal-sum condition. -/
theorem sum_mixed_exterior_sextic_not_bivalent (u c d a b : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 2/3)
    (hc : c ≤ 1) (hd : d ≤ 1) (ha : a ≤ 1) (hab : a^2 ≤ b) (hb : b ≤ 1)
    (hs : 7/2 ≤ c+d+2*a) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+(c : ℂ)*z)*(1+(d : ℂ)*z)*
      (1+2*(a : ℂ)*z+(b : ℂ)*z^2)) := by
  let q : ℝ → ℝ := fun x => (1+c*x)*(1+d*x)*(1+2*a*x+b*x^2)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+(c : ℂ)*(x : ℂ))*(1+(d : ℂ)*(x : ℂ))*
      (1+2*(a : ℂ)*(x : ℂ)+(b : ℂ)*(x : ℂ)^2) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  have hc0 : 1/2 ≤ c := by linarith only [hs,hd,ha]
  have hd0 : 1/2 ≤ d := by linarith only [hs,hc,ha]
  have ha0 : 3/4 ≤ a := by linarith only [hs,hc,hd]
  have hb0 : 0 ≤ b := (sq_nonneg a).trans hab
  have hcd : 0 ≤ (1-c)*(1-d) := mul_nonneg (by linarith only [hc]) (by linarith only [hd])
  have hdef := triple_deficit_product_le (1-c) (1-d) (2*(1-a))
    (by linarith only [hc]) (by linarith only [hd]) (by linarith only [ha]) (by linarith only [hs])
  have hneg : q (-1) ≤ 1/100 := by
    calc
      q (-1) = (1-c)*(1-d)*(1-2*a+b) := by dsimp only [q]; ring
      _ ≤ (1-c)*(1-d)*(2*(1-a)) := mul_le_mul_of_nonneg_left (by linarith only [hb]) hcd
      _ ≤ 1/216 := hdef
      _ ≤ 1/100 := by norm_num
  have haHalf : (1/4 : ℝ) ≤ 1-a+b/4 := by
    have hh := mul_nonneg (show 0 ≤ 1-a by linarith only [ha]) (show 0 ≤ 3-a by linarith only [ha])
    nlinarith only [hh,hab]
  have hhalf : (1/16 : ℝ) ≤ q (-1/2) := by
    calc
      (1/16 : ℝ) = (1/2)*(1/2)*(1/4)*1 := by norm_num
      _ ≤ (1-c/2)*(1-d/2)*(1-a+b/4)*1 := real_four_product_mono _ _ _ _ _ _ _ _
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hc]) (by linarith only [hd]) haHalf le_rfl
      _ = q (-1/2) := by dsimp only [q]; ring
  have hpos : 1 ≤ q (5/6) := by
    calc
      (1 : ℝ) = 1*1*1*1 := by norm_num
      _ ≤ (1+5*c/6)*(1+5*d/6)*(1+5*a/3+25*b/36)*1 := real_four_product_mono _ _ _ _ _ _ _ _
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hc0]) (by linarith only [hd0]) (by linarith only [ha0,hb0]) le_rfl
      _ = q (5/6) := by dsimp only [q]; ring
  exact real_late_small_boundary_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hpos

end Goodman
end
end
