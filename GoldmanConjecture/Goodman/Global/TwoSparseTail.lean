module

public import Goodman.Global.NearDegreeComplete

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The first Goodman row has every weight at least p+1. -/
theorem d_first_ge_target (p k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
    (p : ℝ)+1 ≤ D p k (p+1) := by
  rw [d_first_binomial p k hk hkp]
  have hpr : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (1 : ℝ) ≤ p := by linarith only [hpr,hkr]
  apply (le_div_iff₀ (show 0 < (p : ℝ)+k+1 by linarith only [hp,hkr])).2
  by_cases he : k = p
  · subst k
    rw [Nat.sub_self,zero_add,Nat.choose_one_right]
    push_cast
    nlinarith only [mul_nonneg (show 0 ≤ (p : ℝ)-1 by linarith only [hp]) (show 0 ≤ 2*(p : ℝ)+1 by positivity)]
  · have hm : 2 ≤ p-k+1 := by omega
    have hm' : p-k+1 ≤ p := by omega
    have hchoose : ∀ j : ℕ, 2 ≤ j → j ≤ p → (2*p+1).choose 2 ≤ (2*p+1).choose j := by
      intro j hj hjp
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases h : j+1 = 2
        · rw [h]
        · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega : j < (2*p+1)/2))
    have htwo := Nat.choose_succ_right_eq (2*p+1) 1
    rw [Nat.choose_one_right,show 2*p+1-1 = 2*p by omega] at htwo
    have htwo' : ((2*p+1).choose 2 : ℝ)*2 = (2*(p : ℝ)+1)*(2*(p : ℝ)) := by exact_mod_cast htwo
    have hc : ((2*p+1).choose 2 : ℝ) ≤ ((2*p+1).choose (p-k+1) : ℝ) := by exact_mod_cast hchoose (p-k+1) hm hm'
    have hC : (p : ℝ)*(2*p+1) ≤ ((2*p+1).choose (p-k+1) : ℝ) := by nlinarith only [hc,htwo']
    have hC' := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    have hK := mul_le_mul_of_nonneg_right hkr (show 0 ≤ 2*(p : ℝ)*(2*p+1) by positivity)
    have hD := mul_le_mul_of_nonneg_left (show (p : ℝ)+k+1 ≤ 2*p+1 by linarith only [hpr]) (show 0 ≤ (p : ℝ)+1 by positivity)
    have hP := mul_le_mul_of_nonneg_right (show (p : ℝ)+1 ≤ 2*p by linarith only [hp]) (show 0 ≤ 2*(p : ℝ)+1 by positivity)
    nlinarith only [hC',hK,hD,hP]

/-- Every valid Goodman weight dominates the target index. -/
theorem d_ge_target (p k n : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    (n : ℝ) ≤ D p k n := by
  have hfirst := d_first_ge_target p k hk hkp
  rw [← abs_oddBasis_eq_D p k (p+1) hk hkp (by omega)] at hfirst
  rw [← abs_oddBasis_eq_D p k n hk hkp hn]
  unfold oddBasis at hfirst ⊢
  simp only [Finset.prod_div_distrib,abs_mul] at hfirst ⊢
  let J := (Finset.range p).erase (k-1)
  let F (x : ℝ) := ∏ j ∈ J, (x^2-((j+1 : ℕ) : ℝ)^2)
  let G := |∏ j ∈ J, ((k : ℝ)^2-((j+1 : ℕ) : ℝ)^2)|
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hP : 0 < (p : ℝ)+1 := by positivity
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hPN : (p : ℝ)+1 ≤ n := by exact_mod_cast (show p+1 ≤ n by omega)
  have hf0 (x : ℝ) (hx : (p : ℝ)+1 ≤ x) : 0 ≤ F x := by
    apply Finset.prod_nonneg
    intro j hj
    have hj' : ((j+1 : ℕ) : ℝ) ≤ p := by
      exact_mod_cast (show j+1 ≤ p by have hh := Finset.mem_range.mp (Finset.mem_of_mem_erase hj); omega)
    have hj0 : 0 ≤ ((j+1 : ℕ) : ℝ) := by positivity
    nlinarith only [mul_nonneg (show 0 ≤ x-((j+1 : ℕ) : ℝ) by linarith only [hx,hj']) (show 0 ≤ x+((j+1 : ℕ) : ℝ) by linarith only [hx,hP,hj0])]
  have hf : F ((p : ℝ)+1) ≤ F n := by
    apply Finset.prod_le_prod₀
    · intro j hj
      have hj' : ((j+1 : ℕ) : ℝ) ≤ p := by
        exact_mod_cast (show j+1 ≤ p by have hh := Finset.mem_range.mp (Finset.mem_of_mem_erase hj); omega)
      have hj0 : 0 ≤ ((j+1 : ℕ) : ℝ) := by positivity
      nlinarith only [mul_nonneg (show 0 ≤ (p : ℝ)+1-((j+1 : ℕ) : ℝ) by linarith only [hj']) (show 0 ≤ (p : ℝ)+1+((j+1 : ℕ) : ℝ) by positivity)]
    · intro j hj
      nlinarith only [mul_nonneg (sub_nonneg.mpr hPN) (show 0 ≤ (n : ℝ)+p+1 by positivity)]
  rw [Nat.cast_add,Nat.cast_one] at hfirst
  change (p : ℝ)+1 ≤ |((p : ℝ)+1)/k| * |F ((p : ℝ)+1)/(∏ j ∈ J, ((k : ℝ)^2-((j+1 : ℕ) : ℝ)^2))| at hfirst
  change (n : ℝ) ≤ |(n : ℝ)/k| * |F n/(∏ j ∈ J, ((k : ℝ)^2-((j+1 : ℕ) : ℝ)^2))|
  rw [abs_of_nonneg (div_nonneg hP.le hK.le),abs_div,abs_of_nonneg (hf0 _ le_rfl)] at hfirst
  rw [abs_of_nonneg (div_nonneg hN.le hK.le),abs_div,abs_of_nonneg (hf0 _ hPN)]
  change (p : ℝ)+1 ≤ (((p : ℝ)+1)/k)*(F ((p : ℝ)+1)/G) at hfirst
  change (n : ℝ) ≤ ((n : ℝ)/k)*(F n/G)
  have hfirst' : (p : ℝ)+1 ≤ ((p : ℝ)+1)*((F ((p : ℝ)+1)/G)/k) := by
    calc
      _ ≤ (((p : ℝ)+1)/k)*(F ((p : ℝ)+1)/G) := hfirst
      _ = _ := by ring
  have h1 : (1 : ℝ) ≤ (F ((p : ℝ)+1)/G)/k := by
    by_contra h
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hP
    linarith only [hfirst',hh]
  have hG : 0 ≤ G := abs_nonneg _
  have h2 : (1 : ℝ) ≤ (F n/G)/k := h1.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hf hG) hK.le)
  calc
    (n : ℝ) = (n : ℝ)*1 := by ring
    _ ≤ (n : ℝ)*((F n/G)/k) := mul_le_mul_of_nonneg_left h2 hN.le
    _ = _ := by ring

/-- All Goodman rows when the only coefficients above p are the last two
    adjacent coefficients, at arbitrarily high degree. -/
theorem polynomial_two_sparse_tail_goodman (P : Polynomial ℂ) (p : ℕ)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (hd : p+2 ≤ P.natDegree)
    (hs : ∀ j, p < j → j+1 < P.natDegree → P.coeff j = 0)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  let q := P.natDegree-2
  have hq : p ≤ q := by dsimp [q]; omega
  have hdq : P.natDegree = q+2 := by dsimp [q]; omega
  have hh := polynomial_two_exterior_bound P q hdq (valence_monotone hq hv)
  obtain ⟨hm,hw⟩ := horner_majorants_sum (fun j => ‖P.coeff j‖) q
  have heM : hornerMass (fun j => ‖P.coeff j‖) q = ∑ j ∈ Finset.range p, ‖P.coeff (j+1)‖ := by
    rw [hm,Finset.sum_range_succ']
    simp only [h0,norm_zero,add_zero]
    symm
    apply Finset.sum_subset (Finset.range_mono hq)
    intro j hj hjp
    rw [hs (j+1) (by have ht := Finset.mem_range.mp hj; have ht' : ¬j < p := fun h => hjp (Finset.mem_range.mpr h); omega) (by have ht := Finset.mem_range.mp hj; omega),norm_zero]
  have heW : hornerMoment (fun j => ‖P.coeff j‖) q =
      ∑ j ∈ Finset.range p, ((q : ℝ)+1-((j+1 : ℕ) : ℝ))*‖P.coeff (j+1)‖ := by
    rw [hw,Finset.sum_range_succ']
    simp only [h0,norm_zero,mul_zero,add_zero]
    symm
    apply Finset.sum_subset (Finset.range_mono hq)
    intro j hj hjp
    rw [hs (j+1) (by have ht := Finset.mem_range.mp hj; have ht' : ¬j < p := fun h => hjp (Finset.mem_range.mpr h); omega) (by have ht := Finset.mem_range.mp hj; omega),norm_zero,mul_zero]
  have hbound : 0 ≤ bound p n P.coeff := by
    unfold bound
    exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n (by have ht := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))
  by_cases h1 : n = q+1
  · subst n
    apply hh.1.trans
    rw [heM,heW,← Finset.sum_add_distrib]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hk : j+1 ≤ p := by have ht := Finset.mem_range.mp hj; omega
    have hweight := d_ge_target p (j+1) (q+1) (by omega) hk hn
    push_cast at hweight
    have hj0 : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have hmul := mul_le_mul_of_nonneg_right (show (q : ℝ)+2-((j+1 : ℕ) : ℝ) ≤ D p (j+1) (q+1) by linarith only [hweight,hj0]) (norm_nonneg (P.coeff (j+1)))
    linarith only [hmul]
  by_cases h2 : n = q+2
  · subst n
    apply hh.2.trans
    rw [heW]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hk : j+1 ≤ p := by have ht := Finset.mem_range.mp hj; omega
    have hweight := d_ge_target p (j+1) (q+2) (by omega) hk hn
    push_cast at hweight
    have hj0 : 0 ≤ ((j+1 : ℕ) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [hweight,hj0]) (norm_nonneg _)
  have hz : P.coeff n = 0 := by
    by_cases ht : P.natDegree < n
    · exact coeff_eq_zero_of_natDegree_lt ht
    · exact hs n hn (by omega)
  rw [hz,norm_zero]
  exact hbound

end Goodman
end
end
