module

public import Goodman.Global.ExteriorFibers

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Dividing by an exterior linear factor controls each low coefficient of
    the quotient by the low coefficients of the dividend. The factor norm
    is retained, so it cancels when the factors are restored. -/
theorem exterior_division_jet (R : Polynomial ℂ) (a : ℂ) (p : ℕ) (M : ℝ)
    (ha : 1 ≤ ‖a‖) (hM : ∀ j ≤ p, ‖(R*(X-C a)).coeff j‖ ≤ M) :
    ∀ j ≤ p, ‖R.coeff j‖ * ‖a‖ ≤ ((j : ℝ)+1)*M := by
  intro j
  induction j with
  | zero =>
    intro hj
    have h := hM 0 hj
    rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, norm_neg, norm_mul] at h
    simpa using h
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have h := hM (j+1) hj
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C] at h
    have hrel : R.coeff (j+1)*a = R.coeff j - (R.coeff j - R.coeff (j+1)*a) := by ring
    have htri : ‖R.coeff (j+1)‖*‖a‖ ≤ ‖R.coeff j‖ + M := by
      rw [← norm_mul, hrel]
      exact (norm_sub_le _ _).trans (add_le_add_right h _)
    have hs : ‖R.coeff j‖ ≤ ‖R.coeff j‖*‖a‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (norm_nonneg (R.coeff j))
    push_cast
    linarith only [hprev, htri, hs]

/-- A uniform bound on all coefficients of the quotient propagates back
    through a linear exterior factor with cost at most twice its norm. -/
theorem exterior_multiply_envelope (R : Polynomial ℂ) (a : ℂ) (L : ℝ)
    (ha : 1 ≤ ‖a‖) (hL : ∀ j, ‖R.coeff j‖ ≤ L) :
    ∀ n, ‖(R*(X-C a)).coeff n‖ ≤ 2*L*‖a‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg (R.coeff 0)).trans (hL 0)
  have hscale : L ≤ L*‖a‖ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha hL0
  intro n
  cases n with
  | zero =>
    rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, norm_neg, norm_mul]
    have hh := mul_le_mul_of_nonneg_right (hL 0) (norm_nonneg a)
    nlinarith only [hh, mul_nonneg hL0 (norm_nonneg a)]
  | succ n =>
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
    have hh := norm_sub_le (R.coeff n) (R.coeff (n+1)*a)
    rw [norm_mul] at hh
    have hh2 := mul_le_mul_of_nonneg_right (hL (n+1)) (norm_nonneg a)
    linarith only [hh, hh2, hL n, hscale]

/-- Factor-based degree-dependent envelope. No assumptions on the roots of
    Q, no sparsity, and no assumption of a univalent composition. -/
theorem exterior_factor_jet_envelope (s : Finset ℂ) (Q : Polynomial ℂ) (p : ℕ)
    (hQ : Q.natDegree ≤ p) (hs : ∀ a ∈ s, 1 ≤ ‖a‖) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j ≤ p, ‖((∏ a ∈ s, (X-C a))*Q).coeff j‖ ≤ M) :
    ∀ n, ‖((∏ a ∈ s, (X-C a))*Q).coeff n‖ ≤ (2*((p : ℝ)+1))^s.card*M := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    intro n
    simp only [Finset.prod_empty, one_mul, Finset.card_empty, pow_zero] at hM ⊢
    by_cases hn : n ≤ p
    · exact hM n hn
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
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
    rw [he] at hM
    let M' : ℝ := (((p : ℝ)+1)*M)/‖a‖
    have hM' : 0 ≤ M' := div_nonneg (mul_nonneg (by positivity) hM0) hpos.le
    have hjet : ∀ j ≤ p, ‖R.coeff j‖ ≤ M' := by
      intro j hj
      apply (le_div_iff₀ hpos).2
      have hh := exterior_division_jet R a p M ha1 hM j hj
      have hjp : (j : ℝ) ≤ p := by exact_mod_cast hj
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hjp]) hM0)
    have hR : ∀ n, ‖R.coeff n‖ ≤ (2*((p : ℝ)+1))^s.card*M' := ih hs' M' hM' hjet
    intro n
    rw [he, Finset.card_insert_of_notMem ha, pow_succ]
    calc
      ‖(R*(X-C a)).coeff n‖ ≤ 2*((2*((p : ℝ)+1))^s.card*M')*‖a‖ :=
        exterior_multiply_envelope R a _ ha1 hR n
      _ = _ := by
        dsimp only [M']
        field_simp [ne_of_gt hpos]

/-- Every nonconstant p-valent polynomial obeys a finite-degree coefficient
    envelope in terms of its first p+1 coefficients. The small shift w is
    eliminated by an arbitrary epsilon argument. -/
theorem polynomial_degree_envelope (P : Polynomial ℂ) (p : ℕ)
    (hder : P.derivative ≠ 0) (hv : AtMostValent p P.eval) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j ≤ p, ‖P.coeff j‖ ≤ M) (n : ℕ) (hn : 0 < n) :
    ‖P.coeff n‖ ≤ (2*((p : ℝ)+1))^(P.natDegree-p)*M := by
  let K : ℝ := (2*((p : ℝ)+1))^(P.natDegree-p)
  have hK : 0 < K := by dsimp only [K]; positivity
  by_contra hnot
  have hgap : 0 < ‖P.coeff n‖-K*M := sub_pos.mpr (lt_of_not_ge hnot)
  let ε : ℝ := (‖P.coeff n‖-K*M)/(2*K)
  have hε : 0 < ε := div_pos hgap (mul_pos (by norm_num) hK)
  obtain ⟨w, r, hw, hi, hr⟩ := polynomial_regular_fibers P hder ε hε
  obtain ⟨E, hE, hrootE⟩ := exterior_fiber_card_ge hv w r hi hr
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
  have hlow : ∀ j ≤ p, ‖((∏ a ∈ s, (X-C a))*Q).coeff j‖ ≤ M+ε := by
    intro j hj
    rw [← he, coeff_sub]
    by_cases hj0 : j = 0
    · subst j
      rw [coeff_C_zero]
      exact (norm_sub_le _ _).trans (add_le_add (hM 0 hj) hw.le)
    · rw [coeff_C_of_ne_zero hj0, sub_zero]
      linarith only [hM j hj, hε]
  have hb := exterior_factor_jet_envelope s Q p hQ (fun a ha => (hroot a ha).1)
    (M+ε) (add_nonneg hM0 hε.le) hlow n
  rw [← he, coeff_sub, coeff_C_of_ne_zero (Nat.ne_of_gt hn), sub_zero] at hb
  rw [hs] at hb
  have hfinal : ‖P.coeff n‖ ≤ K*(M+ε) := hb
  have hcancel : K*ε = (‖P.coeff n‖-K*M)/2 := by
    dsimp only [ε]
    field_simp [ne_of_gt hK]
  linarith only [hfinal, hcancel, hgap]

end Goodman
end
end
