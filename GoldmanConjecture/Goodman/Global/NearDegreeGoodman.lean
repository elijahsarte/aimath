module

public import Goodman.Global.PowerWeightScaling
public import Goodman.Global.TwoExteriorRoots

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The absolute odd interpolation row increases with the target index. -/
theorem d_target_mono (p k n N : ℕ) (hk : 0 < k) (hkp : k ≤ p)
    (hpn : p < n) (hnN : n ≤ N) : D p k n ≤ D p k N := by
  rw [← abs_oddBasis_eq_D p k n hk hkp hpn,
      ← abs_oddBasis_eq_D p k N hk hkp (lt_of_lt_of_le hpn hnN)]
  unfold oddBasis
  simp only [Finset.prod_div_distrib,abs_mul]
  have hn : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hprod (v : ℕ) (hv : p < v) :
      0 ≤ ∏ j ∈ (Finset.range p).erase (k-1), ((v : ℝ)^2-((j+1 : ℕ) : ℝ)^2) := by
    apply Finset.prod_nonneg
    intro j hj
    have hjv : ((j+1 : ℕ) : ℝ) < v := by
      exact_mod_cast (show j+1 < v by have hh := Finset.mem_range.mp (Finset.mem_of_mem_erase hj); omega)
    have hj0 : 0 ≤ ((j+1 : ℕ) : ℝ) := by positivity
    nlinarith only [mul_pos (sub_pos.mpr hjv) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hj0 hjv) hj0)]
  rw [abs_of_nonneg (div_nonneg hn0 (by positivity : 0 ≤ (k : ℝ))),
      abs_of_nonneg (div_nonneg hN0 (by positivity : 0 ≤ (k : ℝ))),
      abs_div,abs_div,abs_of_nonneg (hprod n hpn),abs_of_nonneg (hprod N (lt_of_lt_of_le hpn hnN))]
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right hn (by positivity)
  · apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply Finset.prod_le_prod₀
    · intro j hj
      have hjn : ((j+1 : ℕ) : ℝ) < n := by
        exact_mod_cast (show j+1 < n by have hh := Finset.mem_range.mp (Finset.mem_of_mem_erase hj); omega)
      have hj0 : 0 ≤ ((j+1 : ℕ) : ℝ) := by positivity
      nlinarith only [mul_pos (sub_pos.mpr hjn) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hj0 hjn) hj0)]
    · intro j hj
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hN0 hn0)]
  · exact div_nonneg (hprod n hpn) (abs_nonneg _)
  · positivity

/-- First exterior row in a binomial form with a single rational factor. -/
theorem d_first_binomial (p k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
    D p k (p+1) = 2*(k : ℝ)*((2*p+1).choose (p-k+1) : ℝ)/((p : ℝ)+k+1) := by
  rw [d_eq_binomial_product p k (p+1) hk hkp (by omega)]
  rw [show p+1+p = 2*p+1 by omega]
  have hsym := Nat.choose_symm (n := 2*p+1) (k := p+k) (by omega)
  rw [show 2*p+1-(p+k) = p-k+1 by omega] at hsym
  rw [← hsym,show p+1-k = p-k+1 by omega,Nat.choose_succ_self_right]
  push_cast [Nat.cast_sub hkp]
  have h : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hp : 0 ≤ (p : ℝ) := by positivity
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have h1 : (p : ℝ)+1-k ≠ 0 := by linarith only [h]
  have h2 : (p : ℝ)+k+1 ≠ 0 := by linarith only [hp,hk0]
  have he : ((p : ℝ)+1)^2-(k : ℝ)^2 = ((p : ℝ)+1-k)*((p : ℝ)+k+1) := by ring
  rw [he]
  field_simp [h1,h2]
  ring

/-- Every first-row weight dominates the two-root triangular weight. -/
theorem d_first_ge_linear (p k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
    (p : ℝ)+2-k ≤ D p k (p+1) := by
  rw [d_first_binomial p k hk hkp]
  have hpr : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (1 : ℝ) ≤ p := by linarith only [hpr,hkr]
  apply (le_div_iff₀ (show 0 < (p : ℝ)+k+1 by linarith only [hp,hkr])).2
  by_cases he : k = p
  · subst k
    rw [Nat.sub_self,zero_add,Nat.choose_one_right]
    push_cast
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*(p : ℝ)+1 by linarith only [hp])]
  · have hm : 2 ≤ p-k+1 := by omega
    have hm' : p-k+1 ≤ p := by omega
    have hchoose : ∀ j : ℕ, 2 ≤ j → j ≤ p → (2*p+1).choose 2 ≤ (2*p+1).choose j := by
      intro j hj hjp
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases h : j+1 = 2
        · rw [h]
        · have hh : j < (2*p+1)/2 := by omega
          exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hh)
    have hc := hchoose (p-k+1) hm hm'
    have htwo := Nat.choose_succ_right_eq (2*p+1) 1
    rw [Nat.choose_one_right,show 2*p+1-1 = 2*p by omega] at htwo
    have htwo' : ((2*p+1).choose 2 : ℝ)*2 = (2*(p : ℝ)+1)*(2*(p : ℝ)) := by exact_mod_cast htwo
    have hc' : ((2*p+1).choose 2 : ℝ) ≤ ((2*p+1).choose (p-k+1) : ℝ) := by exact_mod_cast hc
    have hC : (p : ℝ)*(2*p+1) ≤ ((2*p+1).choose (p-k+1) : ℝ) := by nlinarith only [hc',htwo']
    have hden : (p : ℝ)+k+1 ≤ 2*p+1 := by linarith only [hpr]
    have hlin : (p : ℝ)+2-k ≤ 2*p := by linarith only [hp,hkr]
    have hlin0 : 0 ≤ (p : ℝ)+2-k := by linarith only [hpr]
    have hC0 := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    have hD := mul_le_mul_of_nonneg_left hden hlin0
    have hL := mul_le_mul_of_nonneg_right hlin (show 0 ≤ 2*(p : ℝ)+1 by positivity)
    have hK := mul_le_mul_of_nonneg_right hkr (show 0 ≤ 2*(p : ℝ)*(2*p+1) by positivity)
    nlinarith only [hC0,hD,hL,hK]

/-- Express the recursive Horner majorants as weighted sums. -/
theorem horner_majorants_sum (u : ℕ → ℝ) (p : ℕ) :
    hornerMass u p = ∑ j ∈ Finset.range (p+1), u j ∧
    hornerMoment u p = ∑ j ∈ Finset.range (p+1), ((p : ℝ)+1-j)*u j := by
  induction p with
  | zero => simp [hornerMass,hornerMoment]
  | succ p ih =>
    have hm : hornerMass u (p+1) = ∑ j ∈ Finset.range (p+1+1), u j := by
      rw [hornerMass,ih.1,Finset.sum_range_succ (f := u) (n := p+1)]
    refine ⟨hm,?_⟩
    rw [hornerMoment,ih.2,hm,Finset.sum_range_succ (f := u) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => (((p+1 : ℕ) : ℝ)+1-j)*u j) (n := p+1)]
    have hs : (∑ j ∈ Finset.range (p+1), ((p : ℝ)+1-j)*u j) +
        (∑ j ∈ Finset.range (p+1), u j) =
        ∑ j ∈ Finset.range (p+1), (((p+1 : ℕ) : ℝ)+1-j)*u j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      push_cast
      ring
    rw [← add_assoc,hs]
    push_cast
    ring

/-- All Goodman inequalities for arbitrary valence p and degree p+2. -/
theorem polynomial_degree_p_add_two_goodman (P : Polynomial ℂ) (p : ℕ)
    (hd : P.natDegree = p+2) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  have h := polynomial_two_exterior_bound P p hd hv
  obtain ⟨hm,hw⟩ := horner_majorants_sum (fun j => ‖P.coeff j‖) p
  have heM : hornerMass (fun j => ‖P.coeff j‖) p = ∑ j ∈ Finset.range p, ‖P.coeff (j+1)‖ := by
    rw [hm,Finset.sum_range_succ']
    simp only [h0,norm_zero,add_zero]
  have heW : hornerMoment (fun j => ‖P.coeff j‖) p =
      ∑ j ∈ Finset.range p, ((p : ℝ)+1-((j+1 : ℕ) : ℝ))*‖P.coeff (j+1)‖ := by
    rw [hw,Finset.sum_range_succ']
    simp only [h0,norm_zero,mul_zero,add_zero]
  have hsum : hornerMoment (fun j => ‖P.coeff j‖) p + hornerMass (fun j => ‖P.coeff j‖) p ≤ bound p n P.coeff := by
    rw [heM,heW,← Finset.sum_add_distrib]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hk : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hh := (d_first_ge_linear p (j+1) (by omega) hk).trans
      (d_target_mono p (j+1) (p+1) n (by omega) hk (by omega) (by omega))
    have hmul := mul_le_mul_of_nonneg_right hh (norm_nonneg (P.coeff (j+1)))
    linarith only [hmul]
  by_cases h1 : n = p+1
  · subst n
    exact h.1.trans hsum
  · by_cases h2 : n = p+2
    · subst n
      have hmass : 0 ≤ hornerMass (fun j => ‖P.coeff j‖) p := by
        rw [heM]
        exact Finset.sum_nonneg (fun j hj => norm_nonneg _)
      exact h.2.trans (by linarith only [hsum,hmass])
    · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < n by omega),norm_zero]
      unfold bound
      exact Finset.sum_nonneg (fun j hj => mul_nonneg
        (d_nonneg p (j+1) n (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

end Goodman
end
end
