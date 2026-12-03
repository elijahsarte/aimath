module

public import Goodman.Global.FiniteJet

open scoped BigOperators
open Filter
@[expose] public section
noncomputable section

namespace Goodman

/-- The first N coefficients, indexed from zero. -/
def taylorPartial (b : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, b j * z^j

def truncCoeff (b : ℕ → ℂ) (N j : ℕ) : ℂ := if j < N then b j else 0

theorem truncCoeff_eq {b : ℕ → ℂ} {N j : ℕ} (h : j < N) :
    truncCoeff b N j = b j := by
  simp [truncCoeff, h]

theorem truncCoeff_zero {b : ℕ → ℂ} {N j : ℕ} (h : N ≤ j) :
    truncCoeff b N j = 0 := by
  simp [truncCoeff, not_lt_of_ge h]

/-- No analytic or valence assumption is needed for a finite Taylor sum. -/
theorem taylorPartial_analytic (b : ℕ → ℂ) (N : ℕ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (taylorPartial b N) s := by
  intro z _
  induction N with
  | zero =>
    have he : taylorPartial b 0 = (fun _ : ℂ => (0 : ℂ)) := by
      funext x
      change (∑ j ∈ Finset.range 0, b j*x^j) = 0
      simp only [Finset.range_zero, Finset.sum_empty]
    rw [he]
    exact analyticAt_const
  | succ N ih =>
    have he : taylorPartial b (N + 1) =
        taylorPartial b N + (fun _ : ℂ => b N) * (fun x : ℂ => x^N) := by
      funext x
      change (∑ j ∈ Finset.range (N+1), b j*x^j) =
        (∑ j ∈ Finset.range N, b j*x^j) + b N*x^N
      exact Finset.sum_range_succ _ _
    rw [he]
    exact ih.add (analyticAt_const.mul (analyticAt_id.pow N))

/-- The truncated series represents the actual polynomial, not merely a jet. -/
theorem taylorPartial_represents (b : ℕ → ℂ) (N : ℕ) (hb : b 0 = 0) :
    Represents (taylorPartial b N) (truncCoeff b N) := by
  refine ⟨by simp [truncCoeff, hb], ?_⟩
  intro z _
  have hs : HasSum (fun j : ℕ => truncCoeff b N j * z^j)
      (∑ j ∈ Finset.range N, truncCoeff b N j * z^j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [truncCoeff_zero (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))), zero_mul]
  have he : (∑ j ∈ Finset.range N, truncCoeff b N j * z^j) = taylorPartial b N z := by
    unfold taylorPartial
    apply Finset.sum_congr rfl
    intro j hj
    rw [truncCoeff_eq (Finset.mem_range.mp hj)]
  rw [he] at hs
  exact hs

/-- Absolute summability at one positive radius supplies a uniform majorant. -/
theorem radial_term_le (b : ℕ → ℂ) {r S : ℝ} (hr : 0 < r) (hS : 0 ≤ S)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ S) :
    ‖radialCoeff r b j * z^j‖ ≤ ‖b j * ((r*S : ℝ) : ℂ)^j‖ := by
  have he : radialCoeff r b j * z^j = b j * (((r : ℂ)*z)^j) := by
    simp only [radialCoeff, mul_pow, mul_assoc]
  rw [he]
  calc
    ‖b j * (((r : ℂ)*z)^j)‖ = ‖b j‖ * (r * ‖z‖)^j := by
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ ‖b j‖ * (r*S)^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg z))
        (mul_le_mul_of_nonneg_left hz hr.le) j) (norm_nonneg _)
    _ = ‖b j * ((r*S : ℝ) : ℂ)^j‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.le hS)]

/-- Uniform approximation on an enlarged closed disk, derived directly from
    the original HasSum representation by the Weierstrass majorant test. -/
theorem radial_taylor_uniform {f : ℂ → ℂ} {b : ℕ → ℂ} (hb : Represents f b)
    {r S : ℝ} (hr : 0 < r) (hS : 0 ≤ S) (hcap : r*S < 1) :
    TendstoUniformlyOn (fun N => taylorPartial (radialCoeff r b) N)
      (fun z => f ((r : ℂ)*z)) atTop {z : ℂ | ‖z‖ ≤ S} := by
  have hx : ((r*S : ℝ) : ℂ) ∈ disk := by
    change ‖((r*S : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.le hS)]
    exact hcap
  have hu : Summable (fun j : ℕ => ‖b j * ((r*S : ℝ) : ℂ)^j‖) :=
    (hb.2 _ hx).summable.norm
  have hh : TendstoUniformlyOn (fun N => taylorPartial (radialCoeff r b) N)
      (fun z => ∑' j : ℕ, radialCoeff r b j * z^j) atTop {z : ℂ | ‖z‖ ≤ S} :=
    tendstoUniformlyOn_tsum_nat hu (fun j z hz => radial_term_le b hr hS j z hz)
  apply hh.congr_right
  intro z hz
  have hmem : (r : ℂ)*z ∈ disk := by
    change ‖(r : ℂ)*z‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show ‖z‖ ≤ S from hz) hr.le) hcap
  have he : (fun j : ℕ => radialCoeff r b j * z^j) =
      (fun j : ℕ => b j * (((r : ℂ)*z)^j)) := by
    funext j
    simp only [radialCoeff, mul_pow, mul_assoc]
  change (∑' j : ℕ, radialCoeff r b j * z^j) = f ((r : ℂ)*z)
  rw [he]
  exact (hb.2 _ hmem).tsum_eq

/-- The remaining geometric stability problem, stated separately. The limit
    must be multivalent on a strictly larger disk. Uniform convergence
    alone, without analytic control there, is not asserted to suffice. -/
def CompactValenceStability : Prop :=
  ∀ (p : ℕ) (S : ℝ) (f : ℂ → ℂ) (g : ℕ → ℂ → ℂ),
    1 < S → AnalyticOnNhd ℂ f {z | ‖z‖ < S} → AtMostValentRadius p S f →
    (∀ N, AnalyticOnNhd ℂ (g N) {z | ‖z‖ < S}) →
    TendstoUniformlyOn g f atTop {z : ℂ | ‖z‖ ≤ S} →
    ∀ᶠ N in atTop, AtMostValent p (g N)

/-- Reduction to polynomial inequalities and just the geometric stability
    theorem. All series convergence and exact coefficient matching are supplied
    here; no finite-jet approximation hypothesis is needed separately. -/
theorem conjecture_of_compact_stability (hs : CompactValenceStability)
    (hf : FiniteSeriesConjecture) : Conjecture := by
  intro p n f b hp hn ha hv hb
  apply radial_limit_bound p n b
  intro r hr hr1
  let S : ℝ := (1 + 1/r)/2
  have hR : 1 < 1/r := (lt_div_iff₀ hr).2 (by simpa only [one_mul] using hr1)
  have hS : 1 < S := by dsimp [S]; linarith
  have hcap : r*S < 1 := by
    have he : r * (1/r) = 1 := by rw [one_div, mul_inv_cancel₀ hr.ne']
    calc
      r*S = (r + r*(1/r))/2 := by dsimp [S]; ring
      _ = (r+1)/2 := by rw [he]
      _ < 1 := by linarith
  let c := radialCoeff r b
  have hstable := hs p S (fun z => f ((r : ℂ)*z)) (fun N => taylorPartial c N)
    hS (radial_analytic ha hr hcap.le) (radial_valence hv hr hcap.le)
    (fun N => taylorPartial_analytic c N _) (radial_taylor_uniform hb hr (by linarith) hcap)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hstable
  let N := max M (n+1)
  have hvN : AtMostValent p (taylorPartial c N) := hM N (le_max_left _ _)
  have h0 : c 0 = 0 := by simp [c, radialCoeff, hb.1]
  have ht := hf p n (taylorPartial c N) (truncCoeff c N) N hp hn
    (taylorPartial_analytic c N disk) hvN (taylorPartial_represents c N h0)
    (fun j hj => truncCoeff_zero hj.le)
  have hN : n < N := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
  have hmatch : ∀ j, j ≤ n → truncCoeff c N j = c j :=
    fun j hj => truncCoeff_eq (lt_of_le_of_lt hj hN)
  rw [hmatch n le_rfl, bound_eq_of_jet hn hmatch] at ht
  exact ht

end Goodman
end
end
