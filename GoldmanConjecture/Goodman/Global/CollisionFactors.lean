module

public import Goodman.Global.TaylorApproximation

open scoped BigOperators Topology
open Filter Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Distinct polynomial roots can all be removed at once, even for the zero
    polynomial. No bound on the degree of the remaining factor is needed. -/
theorem factor_distinct_roots (Q : Polynomial ℂ) (s : Finset ℂ)
    (h : ∀ a ∈ s, Q.eval a = 0) :
    ∃ R : Polynomial ℂ, Q = (∏ a ∈ s, (X - C a))*R := by
  classical
  induction s using Finset.induction_on generalizing Q with
  | empty => exact ⟨Q, by simp⟩
  | @insert a s ha ih =>
    have hd : X - C a ∣ Q := Polynomial.dvd_iff_isRoot.mpr (h a (Finset.mem_insert_self _ _))
    obtain ⟨R, hR⟩ := hd
    have hr : ∀ b ∈ s, R.eval b = 0 := by
      intro b hb
      have hne : b ≠ a := by
        intro he
        exact ha (he ▸ hb)
      have he := h b (Finset.mem_insert_of_mem hb)
      rw [hR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
    obtain ⟨U, hU⟩ := ih R hr
    refine ⟨U, ?_⟩
    calc
      Q = (X-C a)*R := hR
      _ = (X-C a)*((∏ b ∈ s, (X-C b))*U) := by rw [← hU]
      _ = (∏ b ∈ insert a s, (X-C b))*U := by rw [Finset.prod_insert ha, mul_assoc]

/-- Evaluation commutes with the product of the removed linear factors. -/
theorem eval_linear_factors {ι : Type*} (s : Finset ι) (a : ι → ℂ) (z : ℂ) :
    (∏ i ∈ s, (X-C (a i) : Polynomial ℂ)).eval z = ∏ i ∈ s, (z-a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Polynomial.eval_mul, ih,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Remove p+1 distinct preimages of a common value, retaining a polynomial
    quotient. The indexing is kept even when the limit points later collide. -/
theorem factor_fiber_tuple {m : ℕ} (P : Polynomial ℂ) (w : ℂ) (a : Fin m → ℂ)
    (hi : Function.Injective a) (h : ∀ i, P.eval (a i) = w) :
    ∃ Q : Polynomial ℂ, ∀ z, P.eval z-w = (∏ i, (z-a i))*Q.eval z := by
  classical
  obtain ⟨Q, hQ⟩ := factor_distinct_roots (P-C w) (Finset.univ.image a) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.eval_sub, Polynomial.eval_C, h i, sub_self])
  have hprod : (∏ x ∈ Finset.univ.image a, (X-C x : Polynomial ℂ)) =
      ∏ i, (X-C (a i) : Polynomial ℂ) := by
    rw [Finset.prod_image (fun i _ j _ hij => hi hij)]
  rw [hprod] at hQ
  refine ⟨Q, fun z => ?_⟩
  have he := congrArg (Polynomial.eval z) hQ
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, eval_linear_factors] at he
  exact he

/-- The boundary separation from the unit disk controls the product of all
    removed roots, regardless of their pairwise separation. -/
theorem boundary_factor_lower {m : ℕ} (a : Fin m → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    {t : ℝ} (ht : 1 < t) {z : ℂ} (hz : ‖z‖ = t) :
    (t-1)^m ≤ ∏ i, ‖z-a i‖ := by
  calc
    (t-1)^m = ∏ _i : Fin m, (t-1) := by simp
    _ ≤ ∏ i, ‖z-a i‖ := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact sub_nonneg.mpr ht.le
      · intro i _
        have hh := norm_add_le (z-a i) (a i)
        rw [sub_add_cancel, hz] at hh
        linarith [ha i]

/-- Uniform quotient estimate from maximum modulus. In contrast to inverse
    Vandermonde bounds, no factor of the pairwise root separation occurs. -/
theorem polynomial_fiber_domination {m : ℕ} (P : Polynomial ℂ) (w : ℂ)
    (a : Fin m → ℂ) (hi : Function.Injective a) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hf : ∀ i, P.eval (a i) = w) {t M : ℝ} (ht : 1 < t)
    (hM : ∀ z : ℂ, ‖z‖ = t → ‖P.eval z-w‖ ≤ M) :
    ∀ z : ℂ, ‖z‖ < t → ‖P.eval z-w‖ ≤ (M/(t-1)^m) * ∏ i, ‖z-a i‖ := by
  obtain ⟨Q, hQ⟩ := factor_fiber_tuple P w a hi hf
  have hd : 0 < (t-1)^m := pow_pos (sub_pos.mpr ht) _
  have hb : ∀ z : ℂ, z ∈ frontier (Metric.ball (0 : ℂ) t) →
      ‖Q.eval z‖ ≤ M/(t-1)^m := by
    intro z hz
    have hs := Metric.frontier_ball_subset_sphere hz
    have hzt : ‖z‖ = t := by simpa [Metric.mem_sphere, dist_zero_right] using hs
    have he := hM z hzt
    rw [hQ z, norm_mul, norm_prod] at he
    apply (le_div_iff₀ hd).2
    calc
      ‖Q.eval z‖ * (t-1)^m ≤ ‖Q.eval z‖ * (∏ i, ‖z-a i‖) :=
        mul_le_mul_of_nonneg_left (boundary_factor_lower a ha ht hzt) (norm_nonneg _)
      _ ≤ M := (mul_comm _ _).le.trans he
  intro z hz
  have hzball : z ∈ Metric.ball (0 : ℂ) t := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hq : ‖Q.eval z‖ ≤ M/(t-1)^m :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      Q.differentiable.diffContOnCl hb (subset_closure hzball)
  rw [hQ z, norm_mul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_right hq (Finset.prod_nonneg (fun i _ => norm_nonneg (z-a i)))

/-- Closed unit disks are compact, hence so is the finite product of disks
    containing a whole fiber tuple. No injectivity is claimed in the limit. -/
theorem compact_fiber_subsequence {m : ℕ} (a : ℕ → Fin m → ℂ)
    (ha : ∀ N i, ‖a N i‖ ≤ 1) :
    ∃ c : Fin m → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 c) := by
  let K : Set (Fin m → ℂ) := Set.univ.pi (fun _ => Metric.closedBall (0 : ℂ) 1)
  have hc : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hm : ∀ N, a N ∈ K := by
    intro N i _
    simpa [Metric.mem_closedBall, dist_zero_right] using ha N i
  obtain ⟨c, hmem, φ, hφ, hlim⟩ := hc.tendsto_subseq hm
  refine ⟨c, ?_, φ, hφ, hlim⟩
  intro i
  have hi := hmem i (Set.mem_univ i)
  simpa [Metric.mem_closedBall, dist_zero_right] using hi

/-- The estimate passes through arbitrary root collisions. Pointwise limits
    suffice here because the quotient bound was uniform in the approximants. -/
theorem polynomial_collision_limit {m : ℕ} (P : ℕ → Polynomial ℂ) (w : ℕ → ℂ)
    (a : ℕ → Fin m → ℂ) (c : Fin m → ℂ) (f : ℂ → ℂ) (v : ℂ)
    {t M : ℝ} (ht : 1 < t)
    (hi : ∀ N, Function.Injective (a N)) (ha : ∀ N i, ‖a N i‖ ≤ 1)
    (hf : ∀ N i, (P N).eval (a N i) = w N)
    (hM : ∀ N z, ‖z‖ = t → ‖(P N).eval z-w N‖ ≤ M)
    (hw : Tendsto w atTop (𝓝 v)) (hc : Tendsto a atTop (𝓝 c))
    (hlim : ∀ z, ‖z‖ < t → Tendsto (fun N => (P N).eval z) atTop (𝓝 (f z))) :
    ∀ z : ℂ, ‖z‖ < t → ‖f z-v‖ ≤ (M/(t-1)^m) * ∏ i, ‖z-c i‖ := by
  intro z hz
  have hl : Tendsto (fun N => ‖(P N).eval z-w N‖) atTop (𝓝 ‖f z-v‖) :=
    ((hlim z hz).sub hw).norm
  have hcont : Continuous (fun x : Fin m → ℂ => (M/(t-1)^m) * ∏ i, ‖z-x i‖) := by
    apply continuous_const.mul
    exact continuous_finsetProd _ (fun i _ => (continuous_const.sub (continuous_apply i)).norm)
  have hr : Tendsto (fun N => (M/(t-1)^m) * ∏ i, ‖z-a N i‖) atTop
      (𝓝 ((M/(t-1)^m) * ∏ i, ‖z-c i‖)) :=
    hcont.continuousAt.tendsto.comp hc
  apply le_of_tendsto_of_tendsto hl hr
  exact Eventually.of_forall (fun N => polynomial_fiber_domination (P N) (w N) (a N)
    (hi N) (ha N) (hf N) ht (hM N) z hz)

/-- A whole sequence of bad fibers yields a limiting certificate after
    compact subsequence selection. Repeated entries in c retain multiplicity. -/
theorem polynomial_bad_fiber_certificate {m : ℕ} (P : ℕ → Polynomial ℂ) (w : ℕ → ℂ)
    (a : ℕ → Fin m → ℂ) (f : ℂ → ℂ) (v : ℂ) {t M : ℝ} (ht : 1 < t)
    (hi : ∀ N, Function.Injective (a N)) (ha : ∀ N i, ‖a N i‖ ≤ 1)
    (hf : ∀ N i, (P N).eval (a N i) = w N)
    (hM : ∀ N z, ‖z‖ = t → ‖(P N).eval z-w N‖ ≤ M)
    (hw : Tendsto w atTop (𝓝 v))
    (hlim : ∀ z, ‖z‖ < t → Tendsto (fun N => (P N).eval z) atTop (𝓝 (f z))) :
    ∃ c : Fin m → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ∀ z : ℂ, ‖z‖ < t → ‖f z-v‖ ≤ (M/(t-1)^m) * ∏ i, ‖z-c i‖ := by
  obtain ⟨c, hc, φ, hφ, hlimc⟩ := compact_fiber_subsequence a ha
  have htop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  refine ⟨c, hc, ?_⟩
  exact polynomial_collision_limit (P ∘ φ) (w ∘ φ) (a ∘ φ) c f v ht
    (fun N => hi (φ N)) (fun N => ha (φ N)) (fun N => hf (φ N))
    (fun N => hM (φ N)) (hw.comp htop) hlimc (fun z hz => (hlim z hz).comp htop)

end Goodman
end
end
