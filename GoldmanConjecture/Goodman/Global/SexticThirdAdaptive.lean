module

public import Goodman.Global.SexticAdaptiveDispersion

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- The centered second moment retains the actual reciprocal dispersion. -/
theorem reciprocal_second_adaptive_bound (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*(a+b+c+d)^2‖ ≤
      (16-‖a+b+c+d‖^2)/8 := by
  rw [reciprocal_second_centered_identity,norm_div,norm_neg]
  have h := reciprocal_six_norm_sum ((a-b)^2) ((a-c)^2) ((a-d)^2) ((b-c)^2) ((b-d)^2) ((c-d)^2)
  simp only [norm_pow] at h
  have hd' := reciprocal_adaptive_dispersion a b c d ha hb hc hd
  have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
  rw [h8]
  linarith only [h,hd']

/-- Scalar exclusion with squared first moment at most six. -/
theorem reciprocal_third_adaptive_scalar (s r t : ℝ)
    (hs : 0 ≤ s) (hs4 : s ≤ 4) (hsq : s^2 ≤ 6)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (htri : 1 ≤ r*s+t) :
    s*(5+3*t)/8+r*(16-s^2)/8 ≤ 5*r+4*t := by
  have h1 := mul_nonneg (show 0 ≤ 5*s/8 by positivity) (sub_nonneg.mpr htri)
  have h2 := mul_nonneg hr (sub_nonneg.mpr hsq)
  have h3 := mul_nonneg ht (sub_nonneg.mpr hs4)
  nlinarith only [h1,h2,h3]

/-- General complex third-row comparison using the adaptive second moment. -/
theorem reciprocal_third_adaptive_bound (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hsq : ‖a+b+c+d‖^2 ≤ 6) :
    ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖ ≤
      5*‖u‖+4*‖1-u*(a+b+c+d)‖ := by
  let s : ℂ := a+b+c+d
  let E : ℂ := a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*s^2
  let t : ℝ := ‖1-u*s‖
  have hE : ‖E‖ ≤ (16-‖s‖^2)/8 := reciprocal_second_adaptive_bound a b c d ha hb hc hd
  have hs4 : ‖s‖ ≤ 4 := by
    dsimp only [s]
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have htri : 1 ≤ ‖u‖*‖s‖+t := by
    have he : (u*s)+(1-u*s)=1 := by ring
    have h := norm_add_le (u*s) (1-u*s)
    rw [he,norm_one,norm_mul] at h
    exact h
  have hnorm : ‖s*(5+3*(1-u*s))/8‖ ≤ ‖s‖*(5+3*t)/8 := by
    have h5 : ‖(5:ℂ)‖ = (5:ℝ) := by norm_num
    have h3 : ‖(3:ℂ)‖ = (3:ℝ) := by norm_num
    have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
    have h := norm_add_le (5:ℂ) (3*(1-u*s))
    rw [h5,norm_mul,h3] at h
    rw [norm_div,norm_mul,h8]
    have hh := mul_le_mul_of_nonneg_left h (norm_nonneg s)
    dsimp only [t]
    linarith only [hh]
  have he : s-u*(a*b+a*c+a*d+b*c+b*d+c*d) = s*(5+3*(1-u*s))/8-u*E := by
    dsimp only [E]
    ring
  change ‖s-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖ ≤ 5*‖u‖+4*t
  rw [he]
  have h := norm_sub_le (s*(5+3*(1-u*s))/8) (u*E)
  rw [norm_mul u E] at h
  have hm := mul_le_mul_of_nonneg_left hE (norm_nonneg u)
  have hu := reciprocal_third_adaptive_scalar ‖s‖ ‖u‖ t (norm_nonneg _) hs4 hsq (norm_nonneg _) (norm_nonneg _) htri
  nlinarith only [h,hnorm,hm,hu]

/-- Audit the actual third Goodman row; the first coefficient weight is five, not six. -/
theorem third_row_goodman_bound (b : ℕ → ℂ) :
    bound 2 3 b = 5*‖b 1‖+4*‖b 2‖ := by
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]

/-- Transfer the third-row exclusion to actual normalized polynomial coefficients. -/
theorem sextic_third_normalized_adaptive (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hsq : ‖a+b+c+d‖^2 ≤ 6) : ‖P.coeff 3‖ ≤ bound 2 3 P.coeff := by
  have hq : Q.coeff 0 ≠ 0 := by rw [h0]; norm_num
  obtain ⟨hp1,hp2⟩ := zero_pair_normalized_low_norms P Q u hf hq
  rw [h0,norm_one,mul_one] at hp1
  rw [h0,h1,norm_one,one_mul,div_one] at hp2
  have hp3 : P.coeff 3 = Q.coeff 1-u*Q.coeff 2 := by
    rw [hf,mul_assoc]
    change (X*((X-C u)*Q)).coeff (2+1) = _
    have hx : (X*Q).coeff 2 = Q.coeff 1 := coeff_X_mul Q 1
    have hc' : (C u*Q).coeff 2 = u*Q.coeff 2 := by rw [coeff_C_mul]
    have hout : (X*((X-C u)*Q)).coeff (2+1) = ((X-C u)*Q).coeff 2 := coeff_X_mul ((X-C u)*Q) 2
    rw [hout,sub_mul,coeff_sub,hx,hc']
  rw [third_row_goodman_bound]
  rw [hp1,hp2,hp3,h1,h2]
  exact reciprocal_third_adaptive_bound a b c d u ha hb hc hd hsq

/-- Any normalized third-row counterexample has squared first moment above six. -/
theorem sextic_third_counterexample_adaptive_moment (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) : 6 < ‖a+b+c+d‖^2 := by
  by_contra h
  exact (not_lt_of_ge (sextic_third_normalized_adaptive P Q u a b c d hf h0 h1 h2 ha hb hc hd (le_of_not_gt h))) hbad

end Goodman
end
end
