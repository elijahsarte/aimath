module

public import Goodman.Global.ExteriorFibers

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Prefix sums are the coefficient majorant for division by a normalized exterior factor. -/
def jetPrefix (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | j+1 => jetPrefix b j + b (j+1)

/-- Coefficient majorant for multiplication by a normalized exterior factor. -/
def jetRestore (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | j+1 => b j + b (j+1)

/-- Divide out s exterior factors, truncate to degree p, then restore them.
    Each step preserves the individual input coefficients. -/
def jetEnvelope (p : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, b, n => if n ≤ p then b n else 0
  | s+1, b, n => jetRestore (fun j => jetEnvelope p s (jetPrefix b) j) n

theorem jetPrefix_nonneg (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (n : ℕ) :
    0 ≤ jetPrefix b n := by
  induction n with
  | zero => exact hb 0
  | succ n ih => exact add_nonneg ih (hb (n+1))

/-- Division preserves the full jet majorant, with a scale recording the exterior root norm. -/
theorem scaled_exterior_division (R : Polynomial ℂ) (a : ℂ) (p : ℕ)
    (L : ℝ) (b : ℕ → ℝ) (hL : 0 ≤ L) (ha : 1 ≤ ‖a‖)
    (hb : ∀ j ≤ p, L * ‖(R*(X-C a)).coeff j‖ ≤ b j) :
    ∀ j ≤ p, (L*‖a‖)*‖R.coeff j‖ ≤ jetPrefix b j := by
  intro j
  induction j with
  | zero =>
    intro hj
    have h := hb 0 hj
    rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, norm_neg, norm_mul] at h
    change (L*‖a‖)*‖R.coeff 0‖ ≤ b 0
    calc
      _ = L*(‖R.coeff 0‖*‖a‖) := by ring
      _ ≤ _ := h
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have h := hb (j+1) hj
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C] at h
    have hrel : R.coeff (j+1)*a = R.coeff j - (R.coeff j - R.coeff (j+1)*a) := by ring
    have ht := norm_sub_le (R.coeff j) (R.coeff j - R.coeff (j+1)*a)
    rw [← hrel, norm_mul] at ht
    have hscaled := mul_le_mul_of_nonneg_left ht hL
    have hmono := mul_le_mul_of_nonneg_left ha (mul_nonneg hL (norm_nonneg (R.coeff j)))
    change (L*‖a‖)*‖R.coeff (j+1)‖ ≤ jetPrefix b j + b (j+1)
    simp only [mul_one] at hmono
    linarith only [hscaled, hmono, hprev, h]

/-- Restore an exterior factor without replacing the individual majorants by a maximum. -/
theorem scaled_exterior_restore (R : Polynomial ℂ) (a : ℂ) (L : ℝ)
    (b : ℕ → ℝ) (hL : 0 ≤ L) (ha : 1 ≤ ‖a‖)
    (hb : ∀ j, (L*‖a‖)*‖R.coeff j‖ ≤ b j) :
    ∀ j, L*‖(R*(X-C a)).coeff j‖ ≤ jetRestore b j := by
  intro j
  cases j with
  | zero =>
    rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, norm_neg, norm_mul]
    change L*(‖R.coeff 0‖*‖a‖) ≤ b 0
    calc
      _ = (L*‖a‖)*‖R.coeff 0‖ := by ring
      _ ≤ _ := hb 0
  | succ j =>
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
    have ht := norm_sub_le (R.coeff j) (R.coeff (j+1)*a)
    rw [norm_mul] at ht
    have hscaled := mul_le_mul_of_nonneg_left ht hL
    have hmono := mul_le_mul_of_nonneg_left ha (mul_nonneg hL (norm_nonneg (R.coeff j)))
    simp only [mul_one] at hmono
    change L*‖R.coeff j-R.coeff (j+1)*a‖ ≤ b j + b (j+1)
    linarith only [hscaled, hmono, hb j, hb (j+1)]

/-- Entire exterior factorization, using a coefficientwise recursive majorant. -/
theorem exterior_jet_envelope (s : Finset ℂ) (Q : Polynomial ℂ) (p : ℕ)
    (hQ : Q.natDegree ≤ p) (hs : ∀ a ∈ s, 1 ≤ ‖a‖) (L : ℝ)
    (b : ℕ → ℝ) (hL : 0 ≤ L)
    (hb : ∀ j ≤ p, L*‖((∏ a ∈ s, (X-C a))*Q).coeff j‖ ≤ b j) :
    ∀ n, L*‖((∏ a ∈ s, (X-C a))*Q).coeff n‖ ≤ jetEnvelope p s.card b n := by
  classical
  induction s using Finset.induction_on generalizing L b with
  | empty =>
    intro n
    simp only [Finset.prod_empty, one_mul, Finset.card_empty] at hb ⊢
    by_cases hn : n ≤ p
    · simpa [jetEnvelope, hn] using hb n hn
    · have hz : Q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [jetEnvelope, hn, hz]
  | @insert a s ha ih =>
    let R : Polynomial ℂ := (∏ x ∈ s, (X-C x))*Q
    have he : (∏ x ∈ insert a s, (X-C x))*Q = R*(X-C a) := by
      rw [Finset.prod_insert ha]
      dsimp only [R]
      ring
    have ha1 := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ x ∈ s, 1 ≤ ‖x‖ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    rw [he] at hb
    have hdiv := scaled_exterior_division R a p L b hL ha1 hb
    have hR : ∀ n, (L*‖a‖)*‖R.coeff n‖ ≤ jetEnvelope p s.card (jetPrefix b) n :=
      ih hs' (L*‖a‖) (jetPrefix b) (mul_nonneg hL (norm_nonneg a)) hdiv
    intro n
    rw [he, Finset.card_insert_of_notMem ha, jetEnvelope]
    exact scaled_exterior_restore R a L _ hL ha1 hR n

/-- Continuity of the envelope as every input coefficient receives an additive perturbation. -/
theorem jetEnvelope_continuous (p s : ℕ) (b : ℕ → ℝ → ℝ)
    (hb : ∀ j, Continuous (b j)) (n : ℕ) :
    Continuous (fun x : ℝ => jetEnvelope p s (fun j => b j x) n) := by
  induction s generalizing b n with
  | zero =>
    by_cases hn : n ≤ p
    · simpa [jetEnvelope, hn] using hb n
    · simpa [jetEnvelope, hn] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | succ s ih =>
    have hp : ∀ j, Continuous (fun x : ℝ => jetPrefix (fun k => b k x) j) := by
      intro j
      induction j with
      | zero => exact hb 0
      | succ j hj => exact hj.add (hb (j+1))
    cases n with
    | zero => exact ih _ hp 0
    | succ n => exact (ih _ hp n).add (ih _ hp (n+1))

/-- Bound every positive coefficient of a multivalent polynomial in terms of its entire low jet.
    The factor count is degree minus valence, not the degree of the tested coefficient. -/
theorem polynomial_jet_envelope (P : Polynomial ℂ) (p : ℕ)
    (hder : P.derivative ≠ 0) (hv : AtMostValent p P.eval) (n : ℕ) (hn : 0 < n) :
    ‖P.coeff n‖ ≤ jetEnvelope p (P.natDegree-p) (fun j => ‖P.coeff j‖) n := by
  let T : Set ℝ := {x | ‖P.coeff n‖ ≤ jetEnvelope p (P.natDegree-p) (fun j => ‖P.coeff j‖+x) n}
  have hcont : Continuous (fun x : ℝ => jetEnvelope p (P.natDegree-p) (fun j => ‖P.coeff j‖+x) n) :=
    jetEnvelope_continuous p _ (fun j x => ‖P.coeff j‖+x) (fun _ => continuous_const.add continuous_id) n
  have hclosed : IsClosed T := isClosed_le continuous_const hcont
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ T := by
    intro ε hε
    change ‖P.coeff n‖ ≤ jetEnvelope p (P.natDegree-p) (fun j => ‖P.coeff j‖+ε) n
    obtain ⟨w, roots, hw, hi, hr⟩ := polynomial_regular_fibers P hder ε hε.1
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
    have hlow : ∀ j ≤ p, (1 : ℝ)*‖((∏ a ∈ s, (X-C a))*Q).coeff j‖ ≤ ‖P.coeff j‖+ε := by
      intro j _
      rw [one_mul, ← he, coeff_sub]
      by_cases hj0 : j = 0
      · subst j
        rw [coeff_C_zero]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hw.le)
      · rw [coeff_C_of_ne_zero hj0, sub_zero]
        linarith only [hε.1]
    have hh := exterior_jet_envelope s Q p hQ (fun a ha => (hroot a ha).1)
      1 (fun j => ‖P.coeff j‖+ε) zero_le_one hlow n
    rw [one_mul, ← he, coeff_sub, coeff_C_of_ne_zero (Nat.ne_of_gt hn), sub_zero, hs] at hh
    exact hh
  have hz : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have hmem := closure_minimal hsub hclosed hz
  change ‖P.coeff n‖ ≤ jetEnvelope p (P.natDegree-p) (fun j => ‖P.coeff j‖+0) n at hmem
  simpa only [add_zero] using hmem


/-- A single zero fiber cannot certify univalence: the family z(1-z)^s has
    only the origin in its zero fiber in the unit disk, regardless of s. -/
theorem single_zero_fiber_family (s : ℕ) (z : ℂ) (hz : z ∈ disk)
    (he : z * (1-z)^s = 0) : z = 0 := by
  rcases mul_eq_zero.mp he with h | h
  · exact h
  · have hsub : (1 : ℂ)-z ≠ 0 := by
      intro hzero
      have hz1 : z = 1 := (sub_eq_zero.mp hzero).symm
      have hnorm : ‖z‖ < 1 := hz
      rw [hz1, norm_one] at hnorm
      exact (lt_irrefl (1 : ℝ)) hnorm
    exact False.elim ((pow_ne_zero s hsub) h)

end Goodman
end
end
