module

public import Goodman.Global.TwoExteriorRoots
public import Goodman.Global.JetEnvelope
public import Goodman.Global.SexticRegion

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Exact two-root cancellation is retained at the base of the exterior-factor recursion. -/
def pairBlockBase (p : ℕ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ p then b n else if n = p+1 then hornerMoment b p + hornerMass b p
  else if n = p+2 then hornerMoment b p else 0

def pairBlockEnvelope (p : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, b, n => pairBlockBase p b n
  | k+1, b, n => jetRestore (fun j => pairBlockEnvelope p k (jetPrefix b) j) n

/-- Two distinct exterior zeros and a degree cap give the two-root row,
    also for scaled polynomial coefficients and degree below the cap. -/
theorem pair_block_base_bound (R : Polynomial ℂ) (p : ℕ) (hd : R.natDegree ≤ p+2)
    (a c : ℂ) (hac : a ≠ c) (ha : 1 ≤ ‖a‖) (hc : 1 ≤ ‖c‖)
    (hra : R.eval a = 0) (hrc : R.eval c = 0) (L : ℝ) (hL : 0 ≤ L)
    (b : ℕ → ℝ) (hb : ∀ j ≤ p, L*‖R.coeff j‖ ≤ b j) :
    ∀ n, L*‖R.coeff n‖ ≤ pairBlockBase p b n := by
  let S : Polynomial ℂ := C (L : ℂ)*R
  have hs : ∀ j, ‖S.coeff j‖ = L*‖R.coeff j‖ := by
    intro j
    rw [show S = C (L : ℂ)*R from rfl, coeff_C_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hL]
  have hSd : S.natDegree ≤ p+2 := by
    calc
      S.natDegree ≤ (C (L : ℂ)).natDegree + R.natDegree := natDegree_mul_le
      _ ≤ p+2 := by simpa using hd
  have hrev (z : ℂ) (hz : 1 ≤ ‖z‖) (he : R.eval z = 0) :
      reverseHorner S.coeff (p+2) z⁻¹ = 0 := by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
    have hh := reverseHorner_reciprocal S.coeff (p+2) z hz0
    rw [← Polynomial.eval_eq_sum_range' (p := S) (show S.natDegree < p+2+1 by omega) z] at hh
    have he' : S.eval z = 0 := by simp [S, he]
    rw [he'] at hh
    exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ hz0)
  have hne : a⁻¹ ≠ c⁻¹ := by
    intro h
    apply hac
    simpa only [inv_inv] using congrArg (fun z : ℂ => z⁻¹) h
  have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha
  have hic : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hc
  have hh := two_horner_roots_bound S.coeff b p a⁻¹ c⁻¹ hne hia hic
    (hrev a ha hra) (hrev c hc hrc) (fun j hj => by rw [hs]; exact hb j hj)
  intro n
  by_cases hn : n ≤ p
  · simpa only [pairBlockBase, ite_eq_left hn] using hb n hn
  · by_cases hn1 : n = p+1
    · subst n
      rw [pairBlockBase, ite_eq_right hn, ite_eq_left (show p+1 = p+1 from rfl)]
      simpa only [hs] using hh.1
    · by_cases hn2 : n = p+2
      · subst n
        rw [pairBlockBase, ite_eq_right hn, ite_eq_right hn1, ite_eq_left (show p+2 = p+2 from rfl)]
        simpa only [hs] using hh.2
      · have hz : R.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [pairBlockBase, hn, hn1, hn2, hz]

/-- Retain a joint pair of exterior factors and remove the other k individually.
    The recursion is valid for every number of additional exterior factors. -/
theorem exterior_pair_block_envelope (p k : ℕ) (s : Finset ℂ) (Q : Polynomial ℂ)
    (hQ : Q.natDegree ≤ p) (hcard : s.card = k+2) (hs : ∀ a ∈ s, 1 ≤ ‖a‖)
    (L : ℝ) (b : ℕ → ℝ) (hL : 0 ≤ L)
    (hb : ∀ j ≤ p, L*‖((∏ a ∈ s, (X-C a))*Q).coeff j‖ ≤ b j) :
    ∀ n, L*‖((∏ a ∈ s, (X-C a))*Q).coeff n‖ ≤ pairBlockEnvelope p k b n := by
  classical
  induction k generalizing s L b with
  | zero =>
    let R : Polynomial ℂ := (∏ a ∈ s, (X-C a))*Q
    have hd : R.natDegree ≤ p+2 := by
      calc
        R.natDegree ≤ (∏ a ∈ s, (X-C a : Polynomial ℂ)).natDegree+Q.natDegree := natDegree_mul_le
        _ = s.card+Q.natDegree := by
          have hdegE : (∏ a ∈ s, (X-C a : Polynomial ℂ)).natDegree = s.card :=
            natDegree_finsetProd_X_sub_C_eq_card s id
          rw [hdegE]
        _ ≤ p+2 := by omega
    obtain ⟨a,ha,c,hc,hac⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    have hr (z : ℂ) (hz : z ∈ s) : R.eval z = 0 := by
      dsimp only [R]
      have hEval : (∏ a ∈ s, (X-C a : Polynomial ℂ)).eval z = ∏ a ∈ s, (z-a) :=
        eval_linear_factors s id z
      rw [eval_mul, hEval]
      have hp : (∏ x ∈ s, (z-x)) = 0 :=
        Finset.prod_eq_zero hz (sub_self z)
      rw [hp,zero_mul]
    exact pair_block_base_bound R p hd a c hac (hs a ha) (hs c hc) (hr a ha) (hr c hc) L hL b hb
  | succ k ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    let S := s.erase a
    have hS : S.card = k+2 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem ha]
      omega
    let R : Polynomial ℂ := (∏ x ∈ S, (X-C x))*Q
    have hp : (∏ x ∈ s, (X-C x : Polynomial ℂ)) = (X-C a)*(∏ x ∈ S, (X-C x)) := by
      calc
        _ = ∏ x ∈ insert a S, (X-C x : Polynomial ℂ) := by rw [show insert a S = s from Finset.insert_erase ha]
        _ = _ := by rw [Finset.prod_insert (show a ∉ S by simp [S])]
    have he : (∏ x ∈ s, (X-C x))*Q = R*(X-C a) := by rw [hp]; dsimp only [R]; ring
    have ha1 := hs a ha
    have hs' : ∀ x ∈ S, 1 ≤ ‖x‖ := fun x hx => hs x (Finset.mem_erase.mp hx).2
    rw [he] at hb
    have hdiv := scaled_exterior_division R a p L b hL ha1 hb
    have hR : ∀ n, (L*‖a‖)*‖R.coeff n‖ ≤ pairBlockEnvelope p k (jetPrefix b) n :=
      ih S hS hs' (L*‖a‖) (jetPrefix b) (mul_nonneg hL (norm_nonneg a)) hdiv
    intro n
    rw [he, pairBlockEnvelope]
    exact scaled_exterior_restore R a L _ hL ha1 hR n

/-- The paired envelope is continuous in its input jet. -/
theorem pairBlockEnvelope_continuous (p k : ℕ) (b : ℕ → ℝ → ℝ)
    (hb : ∀ j, Continuous (b j)) (n : ℕ) :
    Continuous (fun x : ℝ => pairBlockEnvelope p k (fun j => b j x) n) := by
  induction k generalizing b n with
  | zero =>
    have h := horner_majorants_continuous b hb p
    by_cases hn : n ≤ p
    · simpa [pairBlockEnvelope, pairBlockBase, hn] using hb n
    · by_cases hn1 : n = p+1
      · have hsum : Continuous (fun x : ℝ => hornerMoment (fun j => b j x) p + hornerMass (fun j => b j x) p) := h.2.add h.1
        simpa only [pairBlockEnvelope, pairBlockBase, ite_eq_right hn, ite_eq_left hn1] using hsum
      · by_cases hn2 : n = p+2
        · simpa [pairBlockEnvelope, pairBlockBase, hn, hn1, hn2] using h.2
        · simpa [pairBlockEnvelope, pairBlockBase, hn, hn1, hn2] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | succ k ih =>
    have hp : ∀ j, Continuous (fun x => jetPrefix (fun l => b l x) j) := by
      intro j
      induction j with
      | zero => exact hb 0
      | succ j hj => exact hj.add (hb (j+1))
    cases n with
    | zero => exact ih _ hp 0
    | succ n => exact (ih _ hp n).add (ih _ hp (n+1))

theorem polynomial_pair_block_envelope (P : Polynomial ℂ) (p k : ℕ) (hdeg : P.natDegree = p+k+2)
    (hder : P.derivative ≠ 0) (hv : AtMostValent p P.eval) (n : ℕ) (hn : 0 < n) :
    ‖P.coeff n‖ ≤ pairBlockEnvelope p k (fun j => ‖P.coeff j‖) n := by
  let T : Set ℝ := {x | ‖P.coeff n‖ ≤ pairBlockEnvelope p k (fun j => ‖P.coeff j‖+x) n}
  have hcont : Continuous (fun x : ℝ => pairBlockEnvelope p k (fun j => ‖P.coeff j‖+x) n) :=
    pairBlockEnvelope_continuous p k (fun j x => ‖P.coeff j‖+x) (fun _ => continuous_const.add continuous_id) n
  have hclosed : IsClosed T := isClosed_le continuous_const hcont
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ T := by
    intro ε hε
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p k (fun j => ‖P.coeff j‖+ε) n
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
    have hcard : s.card = k+2 := by omega
    have hh := exterior_pair_block_envelope p k s Q hQ hcard (fun a ha => (hroot a ha).1)
      1 (fun j => ‖P.coeff j‖+ε) zero_le_one hlow n
    rw [one_mul, ← he, coeff_sub, coeff_C_of_ne_zero (Nat.ne_of_gt hn), sub_zero] at hh
    exact hh
  have hz : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have hmem := closure_minimal hsub hclosed hz
  change ‖P.coeff n‖ ≤ pairBlockEnvelope p k (fun j => ‖P.coeff j‖+0) n at hmem
  simpa only [add_zero] using hmem


/-- A paired block improves the uniform sextic fourth and fifth rows. -/
theorem bivalent_sextic_pair_block (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) :
    ‖P.coeff 4‖ ≤ 20*‖P.coeff 1‖+6*‖P.coeff 2‖ ∧
    ‖P.coeff 5‖ ≤ 15*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h4 := polynomial_pair_block_envelope P 2 2 (by omega) hder hv 4 (by decide)
  have h5 := polynomial_pair_block_envelope P 2 2 (by omega) hder hv 5 (by decide)
  norm_num [pairBlockEnvelope,pairBlockBase,jetRestore,jetPrefix,hornerMoment,hornerMass,h0] at h4 h5
  exact ⟨by linarith only [h4], by linarith only [h5]⟩

/-- The fourth Goodman inequality now holds on the larger region |a₂| ≥ |a₁|. -/
theorem bivalent_sextic_fourth_pair_region (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hb : ‖P.coeff 1‖ ≤ ‖P.coeff 2‖) : ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  have h := (bivalent_sextic_pair_block P hd h0 hv).1
  have he : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rw [he]
  linarith only [h,hb]

/-- The remaining sextic inequalities both hold if the linear term vanishes. -/
theorem bivalent_sextic_goodman_critical_origin (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (h1 : P.coeff 1 = 0) (hv : AtMostValent 2 P.eval)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases hn3 : n = 3
  · subst n
    have hh := saturated_origin_coeff_bound P 2 hv (by
      intro j hj
      interval_cases j
      · exact h0
      · exact h1) 1
    rw [hd] at hh
    norm_num [Nat.choose] at hh
    have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [he,h1,norm_zero, mul_zero, zero_add]
    exact hh
  · by_cases hn4 : n = 4
    · subst n
      apply bivalent_sextic_fourth_pair_region P hd h0 hv
      rw [h1,norm_zero]
      exact norm_nonneg _
    · exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
