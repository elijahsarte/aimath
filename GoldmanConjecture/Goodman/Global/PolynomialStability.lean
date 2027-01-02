module

public import Goodman.Global.CollisionContradiction

open scoped BigOperators Topology
open Filter Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Eventual preservation of valence for polynomial approximants, under
    pointwise convergence and a uniform eventual disk bound. -/
theorem bounded_polynomial_stability (p : ℕ) (P : ℕ → Polynomial ℂ) (f : ℂ → ℂ)
    {t M : ℝ} (ht : 1 < t) (hM : 0 ≤ M)
    (ha : AnalyticOnNhd ℂ f {z | ‖z‖ < t}) (hv : AtMostValentRadius p t f)
    (hb : ∀ᶠ N in atTop, ∀ z : ℂ, ‖z‖ ≤ t → ‖(P N).eval z‖ ≤ M)
    (hlim : ∀ z, ‖z‖ < t → Tendsto (fun N => (P N).eval z) atTop (𝓝 (f z))) :
    ∀ᶠ N in atTop, AtMostValent p (P N).eval := by
  classical
  by_contra h
  obtain ⟨B, hB⟩ := eventually_atTop.mp hb
  have hbad : ∀ n : ℕ, ∃ k, n ≤ k ∧ ¬ AtMostValent p (P k).eval := by
    intro n
    by_contra hn
    apply h
    apply eventually_atTop.mpr
    refine ⟨n, fun k hk => ?_⟩
    by_contra hnot
    exact hn ⟨k, hk, hnot⟩
  choose N hN hbadN using (fun n => hbad (max n B))
  have htop : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    exact eventually_atTop.mpr ⟨n, fun k hk => hk.trans ((le_max_left k B).trans (hN k))⟩
  have hbadfib : ∀ n, ∃ (w : ℂ) (a : Fin (p+1) → ℂ),
      (∀ i, ‖a i‖ ≤ 1) ∧ (∀ i, (P (N n)).eval (a i) = w) ∧ Function.Injective a := by
    intro n
    have hn := hbadN n
    unfold AtMostValent at hn
    push Not at hn
    obtain ⟨w, a, hinside, hval, hi⟩ := hn
    exact ⟨w, a, fun i => (show ‖a i‖ < 1 from hinside i).le, hval, hi⟩
  choose w a hinside hf hi using hbadfib
  have hbound : ∀ n z, ‖z‖ ≤ t → ‖(P (N n)).eval z‖ ≤ M :=
    fun n => hB (N n) ((le_max_right n B).trans (hN n))
  have hw : ∀ n, ‖w n‖ ≤ M := by
    intro n
    rw [← hf n 0]
    exact hbound n _ ((hinside n 0).trans ht.le)
  have hmem : ∀ n, w n ∈ Metric.closedBall (0 : ℂ) M := by
    intro n
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw n
  obtain ⟨v, _, φ, hφ, hφlim⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hmem
  have htφ : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hpbound : ∀ n z, ‖z‖ = t → ‖(P (N (φ n))).eval z - w (φ n)‖ ≤ 2*M := by
    intro n z hz
    have hh := norm_sub_le ((P (N (φ n))).eval z) (w (φ n))
    linarith [hbound (φ n) z hz.le, hw (φ n)]
  obtain ⟨c, hc, hdom⟩ := polynomial_bad_fiber_certificate
    (fun n => P (N (φ n))) (w ∘ φ) (a ∘ φ) f v ht
    (fun n => hi (φ n)) (fun n => hinside (φ n)) (fun n => hf (φ n))
    hpbound hφlim (fun z hz => ((hlim z hz).comp htop).comp htφ)
  exact collision_certificate_impossible p f v c ht
    (div_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr ht.le) _)) hc ha hv hdom

/-- Uniform convergence on an enlarged disk supplies the boundedness
    needed by the collision proof on a strictly intermediate disk. -/
theorem uniform_polynomial_stability (p : ℕ) (P : ℕ → Polynomial ℂ) (f : ℂ → ℂ)
    {S : ℝ} (hS : 1 < S) (ha : AnalyticOnNhd ℂ f {z | ‖z‖ < S})
    (hv : AtMostValentRadius p S f)
    (huni : TendstoUniformlyOn (fun N z => (P N).eval z) f atTop {z : ℂ | ‖z‖ ≤ S}) :
    ∀ᶠ N in atTop, AtMostValent p (P N).eval := by
  let t : ℝ := (1+S)/2
  have ht : 1 < t := by dsimp [t]; linarith
  have htS : t < S := by dsimp [t]; linarith
  have hcont : ContinuousOn f (Metric.closedBall (0 : ℂ) t) := by
    intro z hz
    have hzt : ‖z‖ ≤ t := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    exact (ha z (lt_of_le_of_lt hzt htS)).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) t).exists_bound_of_continuousOn hcont
  have hnear := Metric.tendstoUniformlyOn_iff.mp huni 1 zero_lt_one
  have hb : ∀ᶠ N in atTop, ∀ z : ℂ, ‖z‖ ≤ t → ‖(P N).eval z‖ ≤ max 0 A+1 := by
    filter_upwards [hnear] with N hN
    intro z hz
    have hdiff := hN z (hz.trans htS.le)
    have hnorm : ‖f z-(P N).eval z‖ < 1 := by simpa only [dist_eq_norm] using hdiff
    have hfb := hA z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
    have he := norm_add_le (f z) ((P N).eval z-f z)
    have heq : f z + ((P N).eval z-f z) = (P N).eval z := by ring
    rw [heq, norm_sub_rev] at he
    linarith [le_max_right 0 A]
  apply bounded_polynomial_stability p P f (t := t) (M := max 0 A+1) ht (by positivity)
  · intro z hz
    exact ha z (lt_trans hz htS)
  · intro w z hz he hi
    exact hv w z (fun i => lt_trans (hz i) htS) he hi
  · exact hb
  · intro z hz
    exact huni.tendsto_at ((le_of_lt hz).trans htS.le)

/-- Taylor partial sums are evaluations of actual complex polynomials. -/
theorem taylorPartial_as_polynomial (b : ℕ → ℂ) (N : ℕ) :
    (fun z => (∑ j ∈ Finset.range N, monomial j (b j) : Polynomial ℂ).eval z) = taylorPartial b N := by
  funext z
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, taylorPartial]

/-- The unrestricted coefficient conjecture follows from the finite-series
    conjecture alone, using the polynomial-specific approximation theorem.
    This is a proof of the reduction, NOT a proof of the finite-series conjecture. -/
theorem conjecture_of_polynomial_stability (hf : FiniteSeriesConjecture) : Conjecture := by
  intro p n f b hp hn ha hv hb
  apply radial_limit_bound p n b
  intro r hr hr1
  let S : ℝ := (1+1/r)/2
  have hR : 1 < 1/r := (lt_div_iff₀ hr).2 (by simpa only [one_mul] using hr1)
  have hS : 1 < S := by dsimp [S]; linarith
  have hcap : r*S < 1 := by
    have he : r*(1/r) = 1 := by rw [one_div, mul_inv_cancel₀ hr.ne']
    calc
      r*S = (r+r*(1/r))/2 := by dsimp [S]; ring
      _ = (r+1)/2 := by rw [he]
      _ < 1 := by linarith
  let c := radialCoeff r b
  let P : ℕ → Polynomial ℂ := fun N => ∑ j ∈ Finset.range N, monomial j (c j)
  have he : ∀ N, (P N).eval = taylorPartial c N := taylorPartial_as_polynomial c
  have huni : TendstoUniformlyOn (fun N z => (P N).eval z) (fun z => f ((r : ℂ)*z)) atTop
      {z : ℂ | ‖z‖ ≤ S} := by
    have hfun : (fun N z => (P N).eval z) = fun N => taylorPartial c N := funext he
    rw [hfun]
    exact radial_taylor_uniform hb hr (by linarith) hcap
  have hstable := uniform_polynomial_stability p P (fun z => f ((r : ℂ)*z)) hS
    (radial_analytic ha hr hcap.le) (radial_valence hv hr hcap.le) huni
  obtain ⟨M, hM⟩ := eventually_atTop.mp hstable
  let N := max M (n+1)
  have hvN : AtMostValent p (taylorPartial c N) := by
    rw [← he N]
    exact hM N (le_max_left _ _)
  have h0 : c 0 = 0 := by simp [c, radialCoeff, hb.1]
  have ht := hf p n (taylorPartial c N) (truncCoeff c N) N hp hn
    (taylorPartial_analytic c N disk) hvN (taylorPartial_represents c N h0)
    (fun j hj => truncCoeff_zero hj.le)
  have hN : n < N := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
  have hmatch : ∀ j, j ≤ n → truncCoeff c N j = c j :=
    fun j hj => truncCoeff_eq (lt_of_le_of_lt hj hN)
  rw [hmatch n le_rfl, bound_eq_of_jet hn hmatch] at ht
  exact ht

theorem polynomial_series_iff_conjecture : FiniteSeriesConjecture ↔ Conjecture :=
  ⟨conjecture_of_polynomial_stability, finite_series_of_conjecture⟩

end Goodman
end
end
