module

public import Goodman.Global.ExteriorFibers

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Weighted coefficient size at a fixed positive radius below one. -/
def weightedCoeff (P : Polynomial ℂ) (r : ℝ) (j : ℕ) : ℝ :=
  ‖P.coeff j‖ * r^j

/-- The geometric majorant for exterior-factor division is uniform in the
    jet length, unlike the unweighted estimate. -/
theorem weighted_exterior_division (R : Polynomial ℂ) (a : ℂ) (p : ℕ)
    (r M : ℝ) (hr : 0 < r) (hr1 : r < 1) (ha : 1 ≤ ‖a‖) (hM0 : 0 ≤ M)
    (hM : ∀ j ≤ p, weightedCoeff (R*(X-C a)) r j ≤ M) :
    ∀ j ≤ p, weightedCoeff R r j * ‖a‖ ≤ M/(1-r) := by
  let L : ℝ := M/(1-r)
  have hL0 : 0 ≤ L := div_nonneg hM0 (sub_nonneg.mpr hr1.le)
  have hL : (1-r)*L = M := by
    dsimp only [L]
    rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hr1.ne')]
  have hML : M ≤ L := by nlinarith only [hL, mul_nonneg hr.le hL0]
  intro j
  induction j with
  | zero =>
    intro hj
    have h := hM 0 hj
    unfold weightedCoeff at h ⊢
    rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, norm_neg, norm_mul] at h
    simp only [pow_zero, mul_one] at h ⊢
    exact h.trans hML
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have h := hM (j+1) hj
    unfold weightedCoeff at h
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C] at h
    have hrel : R.coeff (j+1)*a = R.coeff j - (R.coeff j - R.coeff (j+1)*a) := by ring
    have htri := norm_sub_le (R.coeff j) (R.coeff j - R.coeff (j+1)*a)
    rw [← hrel, norm_mul] at htri
    have hscaled := mul_le_mul_of_nonneg_right htri (pow_nonneg hr.le (j+1))
    have hprev : weightedCoeff R r j ≤ L := by
      have hn : 0 ≤ weightedCoeff R r j := by unfold weightedCoeff; positivity
      have hs := mul_le_mul_of_nonneg_left ha hn
      rw [mul_one] at hs
      exact hs.trans hp
    have hprev' := mul_le_mul_of_nonneg_right hprev hr.le
    unfold weightedCoeff at hprev' ⊢
    rw [pow_succ] at hscaled h ⊢
    nlinarith only [hscaled, h, hprev', hL]

/-- Multiplication by the same exterior factor costs at most (1+r)|a|. -/
theorem weighted_exterior_multiply (R : Polynomial ℂ) (a : ℂ) (r L : ℝ)
    (hr : 0 ≤ r) (ha : 1 ≤ ‖a‖) (hL0 : 0 ≤ L)
    (hL : ∀ j, weightedCoeff R r j ≤ L) :
    ∀ n, weightedCoeff (R*(X-C a)) r n ≤ (1+r)*L*‖a‖ := by
  have hscale : r*L ≤ r*L*‖a‖ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (mul_nonneg hr hL0)
  intro n
  cases n with
  | zero =>
    have hh := hL 0
    unfold weightedCoeff at hh ⊢
    rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, norm_neg, norm_mul]
    simp only [pow_zero, mul_one] at hh ⊢
    have h1 := mul_le_mul_of_nonneg_right hh (norm_nonneg a)
    nlinarith only [h1, mul_nonneg (mul_nonneg hr hL0) (norm_nonneg a)]
  | succ n =>
    unfold weightedCoeff
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
    have hh := norm_sub_le (R.coeff n) (R.coeff (n+1)*a)
    rw [norm_mul] at hh
    have ht := mul_le_mul_of_nonneg_right hh (pow_nonneg hr (n+1))
    have h0 := mul_le_mul_of_nonneg_right (hL n) hr
    have h1 := mul_le_mul_of_nonneg_right (hL (n+1)) (norm_nonneg a)
    unfold weightedCoeff at h0 h1
    rw [pow_succ] at ht h1 ⊢
    nlinarith only [ht, h0, h1, hscale]

/-- Exterior factorization controls every weighted coefficient with the
    geometric ratio (1+r)/(1-r) per exterior factor. -/
theorem weighted_factor_envelope (s : Finset ℂ) (Q : Polynomial ℂ) (p : ℕ)
    (hQ : Q.natDegree ≤ p) (hs : ∀ a ∈ s, 1 ≤ ‖a‖) (r M : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hM0 : 0 ≤ M)
    (hM : ∀ j ≤ p, weightedCoeff ((∏ a ∈ s, (X-C a))*Q) r j ≤ M) :
    ∀ n, weightedCoeff ((∏ a ∈ s, (X-C a))*Q) r n ≤ ((1+r)/(1-r))^s.card*M := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    intro n
    simp only [Finset.prod_empty, one_mul, Finset.card_empty, pow_zero] at hM ⊢
    by_cases hn : n ≤ p
    · exact hM n hn
    · unfold weightedCoeff
      rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      exact hM0
  | @insert a s ha ih =>
    let R : Polynomial ℂ := (∏ b ∈ s, (X-C b))*Q
    have he : (∏ b ∈ insert a s, (X-C b))*Q = R*(X-C a) := by
      rw [Finset.prod_insert ha]
      dsimp only [R]
      ring
    have ha1 := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ b ∈ s, 1 ≤ ‖b‖ := fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have hpos : 0 < ‖a‖ := lt_of_lt_of_le zero_lt_one ha1
    have hd : 0 < 1-r := sub_pos.mpr hr1
    rw [he] at hM
    let M' : ℝ := (M/(1-r))/‖a‖
    have hM' : 0 ≤ M' := div_nonneg (div_nonneg hM0 hd.le) hpos.le
    have hjet : ∀ j ≤ p, weightedCoeff R r j ≤ M' := by
      intro j hj
      exact (le_div_iff₀ hpos).2 (weighted_exterior_division R a p r M hr hr1 ha1 hM0 hM j hj)
    let K : ℝ := ((1+r)/(1-r))^s.card
    have hR : ∀ n, weightedCoeff R r n ≤ K*M' := ih hs' M' hM' hjet
    have hK0 : 0 ≤ K := pow_nonneg (div_nonneg (by linarith) hd.le) _
    have hcancel : M'*‖a‖ = M/(1-r) := by
      dsimp only [M']
      exact div_mul_cancel₀ _ hpos.ne'
    intro n
    rw [he, Finset.card_insert_of_notMem ha, pow_succ]
    calc
      weightedCoeff (R*(X-C a)) r n ≤ (1+r)*(K*M')*‖a‖ :=
        weighted_exterior_multiply R a r _ hr.le ha1 (mul_nonneg hK0 hM') hR n
      _ = (1+r)*K*(M'*‖a‖) := by ring
      _ = K*((1+r)/(1-r))*M := by rw [hcancel]; ring
      _ = _ := rfl

/-- Every nonconstant p-valent polynomial obeys a radius-weighted coefficient
    envelope in terms of its first p+1 coefficients. The small shift w is
    eliminated by an arbitrary epsilon argument. -/
theorem polynomial_weighted_degree_envelope (P : Polynomial ℂ) (p : ℕ)
    (hder : P.derivative ≠ 0) (hv : AtMostValent p P.eval) (r M : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hM0 : 0 ≤ M)
    (hM : ∀ j ≤ p, weightedCoeff P r j ≤ M) (n : ℕ) (hn : 0 < n) :
    weightedCoeff P r n ≤ ((1+r)/(1-r))^(P.natDegree-p)*M := by
  let K : ℝ := ((1+r)/(1-r))^(P.natDegree-p)
  have hK : 0 < K := pow_pos (div_pos (by linarith) (sub_pos.mpr hr1)) _
  by_contra hnot
  have hgap : 0 < weightedCoeff P r n-K*M := sub_pos.mpr (lt_of_not_ge hnot)
  let ε : ℝ := (weightedCoeff P r n-K*M)/(2*K)
  have hε : 0 < ε := div_pos hgap (mul_pos (by norm_num) hK)
  obtain ⟨w, roots, hw, hi, hr⟩ := polynomial_regular_fibers P hder ε hε
  obtain ⟨E, hE, hrootE⟩ := exterior_fiber_card_ge hv w roots hi hr
  obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq hE
  have hroot : ∀ a ∈ s, 1 ≤ ‖a‖ ∧ P.eval a = w := fun a ha => hrootE a (hsub ha)
  obtain ⟨Q, he⟩ := factor_distinct_roots (P-C w) s (by
    intro z hz
    rw [Polynomial.eval_sub, Polynomial.eval_C, (hroot z hz).2, sub_self])
  have hP : P-C w ≠ 0 := by
    intro hz
    have hd := congrArg Polynomial.derivative hz
    rw [derivative_sub, derivative_C, sub_zero, derivative_zero] at hd
    exact hder hd
  have hprod : (∏ a ∈ s, (X-C a : Polynomial ℂ)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    exact hP he
  have hQ0 : Q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hP he
  have hd := congrArg Polynomial.natDegree he
  have hdegE : (∏ a ∈ s, (X-C a : Polynomial ℂ)).natDegree = s.card :=
    natDegree_finsetProd_X_sub_C_eq_card s id
  rw [natDegree_sub_C, natDegree_mul hprod hQ0, hdegE] at hd
  have hQ : Q.natDegree ≤ p := by omega
  have hlow : ∀ j ≤ p, weightedCoeff ((∏ a ∈ s, (X-C a))*Q) r j ≤ M+ε := by
    intro j hj
    unfold weightedCoeff
    rw [← he, coeff_sub]
    by_cases hj0 : j = 0
    · subst j
      rw [coeff_C_zero, pow_zero, mul_one]
      have h0 := hM 0 hj
      unfold weightedCoeff at h0
      rw [pow_zero, mul_one] at h0
      exact (norm_sub_le _ _).trans (add_le_add h0 hw.le)
    · rw [coeff_C_of_ne_zero hj0, sub_zero]
      have hjM := hM j hj
      unfold weightedCoeff at hjM
      linarith only [hjM, hε]
  have hb := weighted_factor_envelope s Q p hQ (fun a ha => (hroot a ha).1)
    r (M+ε) hr0 hr1 (add_nonneg hM0 hε.le) hlow n
  unfold weightedCoeff at hb
  rw [← he, coeff_sub, coeff_C_of_ne_zero (Nat.ne_of_gt hn), sub_zero] at hb
  rw [hs] at hb
  have hfinal : weightedCoeff P r n ≤ K*(M+ε) := hb
  have hcancel : K*ε = (weightedCoeff P r n-K*M)/2 := by
    dsimp only [ε]
    field_simp [ne_of_gt hK]
  linarith only [hfinal, hcancel, hgap]


end Goodman
end
end
