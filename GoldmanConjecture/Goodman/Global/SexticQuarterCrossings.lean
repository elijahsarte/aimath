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


/-- The first two coefficients after multiplication by a normalized linear factor. -/
theorem normalized_linear_factor_low_coeffs (R : Polynomial ℂ) (t : ℂ) :
    (R*(1+C t*X)).coeff 0 = R.coeff 0 ∧
    (R*(1+C t*X)).coeff 1 = R.coeff 1+t*R.coeff 0 := by
  have he : R*(1+C t*X) = R+X*(C t*R) := by ring
  rw [he]
  constructor
  · simp
  · have hx : (X*(C t*R)).coeff 1 = (C t*R).coeff 0 := coeff_X_mul (C t*R) 0
    have hc : (C t*R).coeff 0 = t*R.coeff 0 := by rw [coeff_C_mul]
    rw [coeff_add,hx,hc]

/-- The normalized first moment identity follows from the factorization. -/
theorem quartic_normalized_first_identity (Q : Polynomial ℂ) (a b c d : ℂ)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X)) :
    Q.coeff 1 = (a+b+c+d)*Q.coeff 0 := by
  let R0 := C (Q.coeff 0)
  let R1 := R0*(1+C a*X)
  let R2 := R1*(1+C b*X)
  let R3 := R2*(1+C c*X)
  have h1 := normalized_linear_factor_low_coeffs R0 a
  have h2 := normalized_linear_factor_low_coeffs R1 b
  have h3 := normalized_linear_factor_low_coeffs R2 c
  have h4 := normalized_linear_factor_low_coeffs R3 d
  change R1.coeff 0 = R0.coeff 0 ∧ R1.coeff 1 = R0.coeff 1+a*R0.coeff 0 at h1
  change R2.coeff 0 = R1.coeff 0 ∧ R2.coeff 1 = R1.coeff 1+b*R1.coeff 0 at h2
  change R3.coeff 0 = R2.coeff 0 ∧ R3.coeff 1 = R2.coeff 1+c*R2.coeff 0 at h3
  have he : Q = R3*(1+C d*X) := hfac
  have hzero : R0.coeff 0 = Q.coeff 0 := by simp [R0]
  have hone : R0.coeff 1 = 0 := by simp [R0]
  calc
    Q.coeff 1 = (R3*(1+C d*X)).coeff 1 := congrArg (fun R : Polynomial ℂ => R.coeff 1) he
    _ = R3.coeff 1+d*R3.coeff 0 := h4.2
    _ = (a+b+c+d)*Q.coeff 0 := by rw [h3.2,h3.1,h2.2,h2.1,h1.2,h1.1,hzero,hone]; ring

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

/-- Complementary algebraic fourth-row bound for two conjugate pairs below the
crossing threshold, expressed in the normalized real coefficients. -/
theorem conjugate_pair_fourth_scalar_bound (u a b A B : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 8/25)
    (ha : a ≤ 1) (hA : A ≤ 1) (hab : a^2 ≤ b) (hAB : A^2 ≤ B)
    (hb : b ≤ 1) (hB : B ≤ 1) (hs0 : 7/2 ≤ 2*(a+A))
    (hs1 : 2*(a+A) ≤ 11/3) :
    |b+B+4*a*A-u*(2*(a*B+A*b))| ≤ 16*u+10*|1-u*(2*(a+A))| := by
  let s : ℝ := 2*(a+A)
  have hs : 7/2 ≤ s := hs0
  have hsu : s ≤ 11/3 := hs1
  have hsp : 0 < s := by linarith only [hs]
  have ha0 : 0 ≤ a := by linarith only [hs0,hA]
  have hA0 : 0 ≤ A := by linarith only [hs0,ha]
  have hb0 : 0 ≤ b := le_trans (sq_nonneg a) hab
  have hB0 : 0 ≤ B := le_trans (sq_nonneg A) hAB
  have hua : 0 ≤ 1-2*u*a := by
    have h := mul_le_mul_of_nonneg_left ha hu0
    linarith only [h,hu1]
  have huA : 0 ≤ 1-2*u*A := by
    have h := mul_le_mul_of_nonneg_left hA hu0
    linarith only [h,hu1]
  have hq0 : 0 ≤ b+B+4*a*A-u*(2*(a*B+A*b)) := by
    nlinarith only [mul_nonneg hb0 huA,mul_nonneg hB0 hua,mul_nonneg ha0 hA0]
  have hq : b+B+4*a*A-u*(2*(a*B+A*b)) ≤ 2-u*s+s^2/4 := by
    dsimp only [s]
    nlinarith only [mul_le_mul_of_nonneg_right hb huA,
      mul_le_mul_of_nonneg_right hB hua,sq_nonneg (a-A)]
  have hcube : s^3 ≤ (11/3 : ℝ)^3 := by
    have h := mul_nonneg (sub_nonneg.mpr hsu)
      (add_nonneg (add_nonneg (sq_nonneg (11/3 : ℝ)) (mul_nonneg (show 0 ≤ (11/3 : ℝ) by norm_num) (le_of_lt hsp))) (sq_nonneg s))
    nlinarith only [h]
  have hgap : s+s^3/4 < 16 := by linarith only [hsu,hcube]
  have hratio : 16+s ≤ 10*s := by linarith only [hs]
  have habs := mul_le_mul_of_nonneg_left (le_abs_self (1-u*s))
    (show 0 ≤ 16+s by linarith only [hsp])
  have hmul := mul_le_mul_of_nonneg_right hratio (abs_nonneg (1-u*s))
  have hqmul := mul_le_mul_of_nonneg_left hq (le_of_lt hsp)
  have hgoal : s*(b+B+4*a*A-u*(2*(a*B+A*b))) ≤ s*(16*u+10*|1-u*s|) := by
    nlinarith only [habs,hmul,hqmul,hgap]
  rw [abs_of_nonneg hq0]
  exact (mul_le_mul_iff_of_pos_left hsp).mp hgoal

/-- The complementary crossing and scalar estimates together cover the large
first-moment two-conjugate-pair family at the certified fourth-row radius. -/
theorem bivalent_conjugate_pair_fourth_scalar_bound (u a b A B : ℝ)
    (hu0 : 0 < u) (hu1 : u ≤ 8/25)
    (ha : a ≤ 1) (hA : A ≤ 1) (hab : a^2 ≤ b) (hAB : A^2 ≤ B)
    (hb : b ≤ 1) (hB : B ≤ 1) (hs : 7/2 ≤ 2*(a+A))
    (hv : AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2))) :
    |b+B+4*a*A-u*(2*(a*B+A*b))| ≤ 16*u+10*|1-u*(2*(a+A))| := by
  by_cases h : 11/6 ≤ a+A
  · exact False.elim (sum_conjugate_quarter_exterior_sextic_not_bivalent u a b A B hu0
      (by linarith only [hu1]) ha hA hab hAB hb hB h hv)
  exact conjugate_pair_fourth_scalar_bound u a b A B (le_of_lt hu0) hu1 ha hA hab hAB hb hB hs (by linarith only [h])

end Goodman
end
end
