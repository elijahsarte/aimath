module

public import Goodman.Global.SexticConjugateRatio
public import Goodman.Global.SexticBoundaryTransfer

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem real_late_quarter_ratio_samples_not_bivalent (f : ℂ → ℂ) (q : ℝ → ℝ)
    (hq : Continuous q) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 2/3)
    (hreal : ∀ x : ℝ, f (x : ℂ) = ((x*(x-u)*q x : ℝ) : ℂ))
    (ha : q (-1) ≤ 1/16) (hb : 0 < q (-1/2))
    (hratio : q (-1) ≤ (1/4)*q (-1/2)) (hc : 1 ≤ q (5/6)) : ¬ AtMostValent 2 f := by
  let g : ℝ → ℝ := fun x => x*(x-u)*q x
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hneg : g (-1) ≤ (1+u)/16 := by
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+u by linarith only [hu0])
    dsimp only [g]
    nlinarith only [hh]
  have hhalf : 0 < g (-1/2) := by
    dsimp only [g]
    exact mul_pos (by nlinarith only [hu0]) hb
  have hpos : (5/36 : ℝ) ≤ g (5/6) := by
    have hh := mul_le_mul (show (5/36 : ℝ) ≤ 5/6*(5/6-u) by linarith only [hu1]) hc
      (show 0 ≤ (1 : ℝ) by norm_num) (show 0 ≤ 5/6*(5/6-u) by linarith only [hu1])
    dsimp only [g]
    nlinarith only [hh]
  have hleft : g (-1) < g (-1/2) := by
    have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 1+u by linarith only [hu0])
    have hd := mul_pos (show 0 < 1/2*(1/2+u)-(1+u)*(1/4) by linarith only [hu0]) hb
    dsimp only [g]
    nlinarith only [hh,hd]
  have hright : g (-1) < g (5/6) := by linarith only [hneg,hpos,hu1]
  have hz : g 0 = 0 := by norm_num [g]
  exact real_late_adaptive_samples_not_bivalent f g hg hreal hleft hright
    (by rw [hz]; exact hhalf) (by rw [hz]; linarith only [hpos])

theorem conjugate_deficit_pair_quarter_ratio (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y ≤ 1/6) :
    (2*x)/(1/4+x)*((2*y)/(1/4+y)) ≤ 1/4 := by
  have hxpos : 0 < 1/4+x := by linarith only [hx]
  have hypos : 0 < 1/4+y := by linarith only [hy]
  have hmul := mul_nonneg (sub_nonneg.mpr hs) (add_nonneg hx hy)
  have hxy : 4*x*y ≤ (1/6)*(x+y) := by nlinarith only [hmul,sq_nonneg (x-y)]
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hxpos hypos)]
  nlinarith only [hxy,hs]

theorem sum_conjugate_quarter_exterior_sextic_not_bivalent (u a b A B : ℝ)
    (hu0 : 0 < u) (hu1 : u ≤ 2/3)
    (ha : a ≤ 1) (hA : A ≤ 1) (hab : a^2 ≤ b) (hAB : A^2 ≤ B)
    (hb : b ≤ 1) (hB : B ≤ 1) (hs : 11/6 ≤ a+A) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2)) := by
  let q : ℝ → ℝ := fun x => (1+2*a*x+b*x^2)*(1+2*A*x+B*x^2)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+2*(a : ℂ)*(x : ℂ)+(b : ℂ)*(x : ℂ)^2)*
      (1+2*(A : ℂ)*(x : ℂ)+(B : ℂ)*(x : ℂ)^2) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  have ha0 : 5/6 ≤ a := by linarith only [hs,hA]
  have hA0 : 5/6 ≤ A := by linarith only [hs,ha]
  have hb0 : 0 ≤ b := (sq_nonneg a).trans hab
  have hB0 : 0 ≤ B := (sq_nonneg A).trans hAB
  have haNeg : 0 ≤ 1-2*a+b := by nlinarith only [sq_nonneg (1-a),hab]
  have hANeg : 0 ≤ 1-2*A+B := by nlinarith only [sq_nonneg (1-A),hAB]
  have hx : 0 ≤ 1-a := by linarith only [ha]
  have hy : 0 ≤ 1-A := by linarith only [hA]
  have hxy : (1-a)+(1-A) ≤ 1/6 := by linarith only [hs]
  have hdef : (1-a)*(1-A) ≤ 1/144 := by
    have hh := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1/6+(1-a)+(1-A) by linarith only [hx,hy])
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
  have hrat := conjugate_deficit_pair_quarter_ratio (1-a) (1-A) hx hy hxy
  have hratio : q (-1) ≤ 1/4*q (-1/2) := by
    calc
      q (-1) = (1-2*a+b)*(1-2*A+B) := by dsimp only [q]; ring
      _ ≤ ((2*(1-a))/(1/4+(1-a))*(1-a+b/4))*
          ((2*(1-A))/(1/4+(1-A))*(1-A+B/4)) := mul_le_mul hra hrA hANeg
            (haNeg.trans hra)
      _ = ((2*(1-a))/(1/4+(1-a))*((2*(1-A))/(1/4+(1-A))))*
          ((1-a+b/4)*(1-A+B/4)) := by ring
      _ ≤ 1/4*((1-a+b/4)*(1-A+B/4)) := mul_le_mul_of_nonneg_right hrat
        (mul_nonneg (by linarith only [haHalf]) (by linarith only [hAHalf]))
      _ = 1/4*q (-1/2) := by dsimp only [q]; ring
  exact real_late_quarter_ratio_samples_not_bivalent _ q hq u hu0 hu1 hreal hneg
    (by linarith only [hhalf]) hratio hpos


/-- Coefficients zero and one of a product of linear factors: the first
moment identity is a consequence of the factorization, not an extra hypothesis. -/
theorem quartic_normalized_first_identity (Q : Polynomial ℂ) (a b c d : ℂ)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X)) :
    Q.coeff 1 = (a+b+c+d)*Q.coeff 0 := by
  conv_lhs => rw [hfac]
  norm_num [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ,
    Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  <;> ring

/-- Remove the independently supplied first-coefficient identity from the
complex boundary-value transfer. -/
theorem sextic_fourth_boundary_from_factorization (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q) (hdeg : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hq : Q.coeff 0 ≠ 0)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ‖Q.eval (-e)‖ < ‖Q.coeff 0‖/16 ∧
      ‖P.eval (-e)‖ < ‖P.coeff 1‖/2 := by
  exact sextic_fourth_exists_small_polynomial_boundary_value P Q u a b c d hf hdeg hE hq
    (quartic_normalized_first_identity Q a b c d hfac) hfac ha hb hc hd hbad

end Goodman
end
end
