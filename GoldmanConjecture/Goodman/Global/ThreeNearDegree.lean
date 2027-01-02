module

public import Goodman.Global.NearDegreeGoodman
public import Goodman.Global.ThreeExteriorRoots

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- First-row weights dominate the three-root triangular weights for p≥3. -/
theorem d_first_ge_triangle (p k : ℕ) (hp : 3 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    ((p : ℝ)+2-k)*((p : ℝ)+3-k)/2 ≤ D p k (p+1) := by
  rw [d_first_binomial p k hk hkp]
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hden : 0 < (p : ℝ)+k+1 := by linarith only [hp',hk']
  apply (le_div_iff₀ hden).2
  by_cases h1 : k = p
  · subst k
    rw [Nat.sub_self,zero_add,Nat.choose_one_right]
    push_cast
    nlinarith only [hp',mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ 2*(p : ℝ)+1 by positivity)]
  · have htwo := Nat.choose_succ_right_eq (2*p+1) 1
    rw [Nat.choose_one_right,show 2*p+1-1 = 2*p by omega] at htwo
    have htwo' : ((2*p+1).choose 2 : ℝ)*2 = (2*(p : ℝ)+1)*(2*(p : ℝ)) := by exact_mod_cast htwo
    by_cases h2 : k+1 = p
    · rw [show p-k+1 = 2 by omega]
      have he : (k : ℝ)+1 = p := by exact_mod_cast h2
      have hC : (p : ℝ)*(2*p+1) = ((2*p+1).choose 2 : ℝ) := by nlinarith only [htwo']
      have hC' := congrArg (fun x : ℝ => 2*(k : ℝ)*x) hC
      have hk2 : (2 : ℝ) ≤ k := by linarith only [he,hp']
      have hkp6 : 6 ≤ 2*(k : ℝ)*p := by
        nlinarith only [hk2,hp',mul_nonneg (show 0 ≤ (k : ℝ)-2 by linarith only [hk2]) (show 0 ≤ (p : ℝ)-3 by linarith only [hp'])]
      have hh := mul_le_mul_of_nonneg_right hkp6 (show 0 ≤ 2*(p : ℝ)+1 by positivity)
      have hlin : (p : ℝ)+k+1 ≤ 2*p+1 := by linarith only [hkp']
      have hlin' := mul_le_mul_of_nonneg_left hlin (by norm_num : (0 : ℝ) ≤ 6)
      have htri : ((p : ℝ)+2-k)*((p : ℝ)+3-k)/2 = 6 := by rw [← he]; ring
      rw [htri]
      nlinarith only [hC',hh,hlin']
    · have hm : 3 ≤ p-k+1 := by omega
      have hm' : p-k+1 ≤ p := by omega
      have hchoose : ∀ j : ℕ, 3 ≤ j → j ≤ p → (2*p+1).choose 3 ≤ (2*p+1).choose j := by
        intro j hj hjp
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases h : j+1 = 3
          · rw [h]
          · have hh : j < (2*p+1)/2 := by omega
            exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hh)
      have hthree := Nat.choose_succ_right_eq (2*p+1) 2
      rw [show 2*p+1-2 = 2*p-1 by omega] at hthree
      have hthree' : ((2*p+1).choose 3 : ℝ)*3 = ((2*p+1).choose 2 : ℝ)*(2*(p : ℝ)-1) := by
        have hh : ((2*p+1).choose 3 : ℝ)*3 = ((2*p+1).choose 2 : ℝ)*((2*p-1 : ℕ) : ℝ) := by exact_mod_cast hthree
        rw [Nat.cast_sub (by omega : 1 ≤ 2*p)] at hh
        push_cast at hh
        exact hh
      have hc : ((2*p+1).choose 3 : ℝ) ≤ ((2*p+1).choose (p-k+1) : ℝ) := by
        exact_mod_cast hchoose (p-k+1) hm hm'
      have htwoMul := congrArg (fun x : ℝ => x*(2*(p : ℝ)-1)) htwo'
      have hC : (2*(p : ℝ)+1)*(2*(p : ℝ))*(2*(p : ℝ)-1) ≤ 6*((2*p+1).choose (p-k+1) : ℝ) := by
        nlinarith only [htwoMul,hthree',hc]
      have htriangle : ((p : ℝ)+1)*((p : ℝ)+2)/2 ≤ 2*(p : ℝ)*(2*p-1)/3 := by
        nlinarith only [mul_nonneg (show 0 ≤ (p : ℝ)-3 by linarith only [hp']) (show 0 ≤ 5*(p : ℝ)+2 by positivity)]
      have ht1 := mul_le_mul_of_nonneg_right (show (p : ℝ)+2-k ≤ p+1 by linarith only [hk']) (show 0 ≤ (p : ℝ)+3-k by linarith only [hkp'])
      have ht2 := mul_le_mul_of_nonneg_left (show (p : ℝ)+3-k ≤ p+2 by linarith only [hk']) (show 0 ≤ (p : ℝ)+1 by positivity)
      have ht : ((p : ℝ)+2-k)*((p : ℝ)+3-k)/2 ≤ 2*(p : ℝ)*(2*p-1)/3 := by
        nlinarith only [ht1,ht2,htriangle]
      have hden' : (p : ℝ)+k+1 ≤ 2*p+1 := by linarith only [hkp']
      have hmul := mul_le_mul_of_nonneg_left hden' (show 0 ≤ ((p : ℝ)+2-k)*((p : ℝ)+3-k)/2 by
        exact div_nonneg (mul_nonneg (by linarith only [hkp']) (by linarith only [hkp'])) (by norm_num))
      have ht' := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*(p : ℝ)+1 by positivity)
      have hkC := mul_le_mul_of_nonneg_right hk' (show 0 ≤ 2*((2*p+1).choose (p-k+1) : ℝ) by positivity)
      nlinarith only [hC,hmul,ht',hkC]

/-- The second target row is at least twice the first for p≥2. -/
theorem d_second_ge_double_first (p k : ℕ) (hp : 2 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    2*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have ha : 0 < ((p : ℝ)+1)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+1-k by linarith only [hkp']) (show 0 < (p : ℝ)+1+k by linarith only [hp',hk'])]
  have hb : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : 2*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ 2*(p : ℝ) by positivity),
      mul_nonneg (show 0 ≤ (p : ℝ)-2 by linarith only [hp']) (show 0 ≤ 4*(p : ℝ)+6 by positivity),hp']
  have he : D p k (p+2)*(((p : ℝ)+2)^2-(k : ℝ)^2) =
      (2*(p : ℝ)+2)*D p k (p+1)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    unfold D
    rw [show p+2+p = (p+1+p)+1 by omega, Nat.factorial_succ,
      show p+2-p-1 = 1 by omega,show p+1-p-1 = 0 by omega]
    simp only [Nat.factorial_one,Nat.factorial_zero,Nat.cast_one,mul_one]
    push_cast
    have hf : ((p+k).factorial : ℝ) ≠ 0 := by positivity
    have hg : ((p-k).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hf,hg,ha.ne',hb.ne'] ; ring
  have hn := d_nonneg p k (p+1) hkp (by omega)
  have hh := mul_le_mul_of_nonneg_right hratio hn
  by_contra h
  have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge h) hb
  nlinarith only [he,hh,hlt]

/-- The second Horner moment is the quadratic triangular sum. -/
theorem horner_second_moment_sum (u : ℕ → ℝ) (p : ℕ) :
    hornerSecondMoment u p = ∑ j ∈ Finset.range (p+1), (((p : ℝ)-j)*((p : ℝ)+1-j)/2)*u j := by
  induction p with
  | zero => simp [hornerSecondMoment]
  | succ p ih =>
    rw [hornerSecondMoment,ih,(horner_majorants_sum u p).2,← Finset.sum_add_distrib,
      Finset.sum_range_succ (f := fun j : ℕ => ((((p+1 : ℕ) : ℝ)-j)*(((p+1 : ℕ) : ℝ)+1-j)/2)*u j) (n := p+1)]
    have he : (∑ j ∈ Finset.range (p+1), ((((p : ℝ)-j)*((p : ℝ)+1-j)/2)*u j + ((p : ℝ)+1-j)*u j)) =
        ∑ j ∈ Finset.range (p+1), ((((p+1 : ℕ) : ℝ)-j)*(((p+1 : ℕ) : ℝ)+1-j)/2)*u j := by
      apply Finset.sum_congr rfl
      intro j hj
      push_cast
      ring
    rw [he]
    simp

/-- All Goodman rows for degree p+3 and p≥3, by three exterior roots. -/
theorem polynomial_degree_p_add_three_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 3 ≤ p)
    (hd : P.natDegree = p+3) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  let u : ℕ → ℝ := fun j => ‖P.coeff j‖
  obtain ⟨hM,hW⟩ := horner_majorants_sum u p
  have hV := horner_second_moment_sum u p
  have hu0 : u 0 = 0 := by simp [u,h0]
  rw [Finset.sum_range_succ'] at hM hW hV
  simp only [hu0,mul_zero,add_zero] at hM hW hV
  have hrows := polynomial_three_exterior_bound P p hd hv
  change ‖P.coeff (p+1)‖ ≤ hornerSecondMoment u p+2*hornerMoment u p+hornerMass u p ∧
    ‖P.coeff (p+2)‖ ≤ 2*hornerSecondMoment u p+3*hornerMoment u p ∧
    ‖P.coeff (p+3)‖ ≤ hornerSecondMoment u p+hornerMoment u p at hrows
  have hfirst : hornerSecondMoment u p+2*hornerMoment u p+hornerMass u p ≤ bound p n P.coeff := by
    rw [hV,hW,hM,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hh := (d_first_ge_triangle p (j+1) hp (by omega) hjp).trans
      (d_target_mono p (j+1) (p+1) n (by omega) hjp (by omega) (by omega))
    have hmul := mul_le_mul_of_nonneg_right hh (norm_nonneg (P.coeff (j+1)))
    dsimp [u]
    nlinarith only [hmul]
  by_cases h1 : n = p+1
  · subst n
    exact hrows.1.trans hfirst
  · by_cases h2 : n = p+2
    · subst n
      apply hrows.2.1.trans
      rw [hV,hW,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      unfold bound
      apply Finset.sum_le_sum
      intro j hj
      have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
      have hh := d_first_ge_triangle p (j+1) hp (by omega) hjp
      have hh' := d_second_ge_double_first p (j+1) (by omega) (by omega) hjp
      have hmul := mul_le_mul_of_nonneg_right (show 2*(((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))/2) ≤ D p (j+1) (p+2) by linarith only [hh,hh']) (norm_nonneg (P.coeff (j+1)))
      have hjr : ((j+1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hjp
      have hpos := mul_nonneg (show 0 ≤ (p : ℝ)+3-((j+1 : ℕ) : ℝ) by linarith only [hjr]) (norm_nonneg (P.coeff (j+1)))
      dsimp [u]
      nlinarith only [hmul,hpos,norm_nonneg (P.coeff (j+1))]
    · by_cases h3 : n = p+3
      · subst n
        have hmass : 0 ≤ hornerMass u p := by rw [hM]; exact Finset.sum_nonneg (fun j _ => norm_nonneg _)
        have hmoment : 0 ≤ hornerMoment u p := by
          rw [hW]
          apply Finset.sum_nonneg
          intro j hj
          have hjp : ((j+1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (show j+1 ≤ p by have hh := Finset.mem_range.mp hj; omega)
          exact mul_nonneg (by linarith only [hjp]) (norm_nonneg _)
        exact hrows.2.2.trans (by linarith only [hfirst,hmass,hmoment])
      · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < n by omega),norm_zero]
        unfold bound
        exact Finset.sum_nonneg (fun j hj => mul_nonneg
          (d_nonneg p (j+1) n (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

end Goodman
end
end
