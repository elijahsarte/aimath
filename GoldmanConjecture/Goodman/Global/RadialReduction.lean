module

public import Goodman.Core

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- Valence on an arbitrary open disk centered at zero. -/
def AtMostValentRadius (p : ℕ) (R : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ (w : ℂ) (z : Fin (p+1) → ℂ),
    (∀ i, ‖z i‖ < R) → (∀ i, f (z i) = w) → ¬ Function.Injective z

/-- Radial dilation preserves valence even on a larger disk, as long as
    the enlarged disk is mapped strictly inside the original disk. -/
theorem radial_valence {p : ℕ} {f : ℂ → ℂ} (hv : AtMostValent p f)
    {r R : ℝ} (hr : 0 < r) (hR : r * R ≤ 1) :
    AtMostValentRadius p R (fun z => f ((r : ℂ)*z)) := by
  intro w z hz hw hi
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine hv w (fun i => (r : ℂ)*z i) ?_ hw ?_
  · intro i
    change ‖(r : ℂ)*z i‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (hz i) hr) hR
  · intro i j hij
    exact hi (mul_left_cancel₀ hrne hij)

/-- Analyticity of the dilated function on the same enlarged disk. -/
theorem radial_analytic {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f disk)
    {r R : ℝ} (hr : 0 < r) (hR : r * R ≤ 1) :
    AnalyticOnNhd ℂ (fun z => f ((r : ℂ)*z)) {z | ‖z‖ < R} := by
  intro z hz
  have hz' : ‖z‖ < R := hz
  have hm : (r : ℂ)*z ∈ disk := by
    change ‖(r : ℂ)*z‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hz' hr) hR
  exact (ha _ hm).fun_comp (analyticAt_const.mul analyticAt_id)

/-- Coefficients of f(rz), with the series tied to the original function. -/
def radialCoeff (r : ℝ) (b : ℕ → ℂ) (j : ℕ) : ℂ := b j * (r : ℂ)^j

theorem radial_represents {f : ℂ → ℂ} {b : ℕ → ℂ} (hb : Represents f b)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Represents (fun z => f ((r : ℂ)*z)) (radialCoeff r b) := by
  refine ⟨?_, ?_⟩
  · simp [radialCoeff, hb.1]
  · intro z hz
    have hz' : ‖z‖ < 1 := hz
    have hm : (r : ℂ)*z ∈ disk := by
      change ‖(r : ℂ)*z‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      calc
        r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg z)
        _ < 1 := by simpa only [one_mul] using hz'
    have he : (fun j : ℕ => radialCoeff r b j * z ^ j) =
        (fun j : ℕ => b j * (((r : ℂ)*z) ^ j)) := by
      funext j
      simp only [radialCoeff, mul_pow, mul_assoc]
    rw [he]
    exact hb.2 _ hm

/-- A sharp inequality on every radial dilation passes to the original
    coefficients, with no loss in the constants. -/
theorem radial_limit_bound (p n : ℕ) (b : ℕ → ℂ)
    (h : ∀ r : ℝ, 0 < r → r < 1 →
      ‖radialCoeff r b n‖ ≤ bound p n (radialCoeff r b)) :
    ‖b n‖ ≤ bound p n b := by
  let S : Set ℝ := {r | ‖radialCoeff r b n‖ ≤ bound p n (radialCoeff r b)}
  have hleft : Continuous (fun r : ℝ => ‖radialCoeff r b n‖) := by
    unfold radialCoeff
    fun_prop
  have hright : Continuous (fun r : ℝ => bound p n (radialCoeff r b)) := by
    unfold bound radialCoeff
    fun_prop
  have hs : IsClosed S := isClosed_le hleft hright
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ S := fun r hr => h r hr.1 hr.2
  have hone : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  have hmem := closure_minimal hsub hs hone
  change ‖radialCoeff 1 b n‖ ≤ bound p n (radialCoeff 1 b) at hmem
  have he : radialCoeff 1 b = b := by
    funext j
    simp [radialCoeff]
  simpa only [he] using hmem

/-- It suffices to handle maps that are analytic AND at most p-valent on
    an open disk strictly larger than the unit disk. -/
def ExtendedConjecture : Prop :=
  ∀ (p n : ℕ) (f : ℂ → ℂ) (b : ℕ → ℂ) (R : ℝ),
    0 < p → p < n → 1 < R →
    AnalyticOnNhd ℂ f {z | ‖z‖ < R} → AtMostValentRadius p R f →
    Represents f b → ‖b n‖ ≤ bound p n b

theorem conjecture_of_extended (h : ExtendedConjecture) : Conjecture := by
  intro p n f b hp hn ha hv hb
  apply radial_limit_bound p n b
  intro r hr hr1
  have hR : 1 < 1/r := (lt_div_iff₀ hr).2 (by simpa only [one_mul] using hr1)
  have hrR : r * (1/r) ≤ 1 := by
    calc
      r * (1/r) = 1 := by rw [one_div, mul_inv_cancel₀ hr.ne']
      _ ≤ 1 := le_rfl
  exact h p n _ _ (1/r) hp hn hR (radial_analytic ha hr hrR)
    (radial_valence hv hr hrR) (radial_represents hb hr hr1.le)

theorem extended_of_conjecture (h : Conjecture) : ExtendedConjecture := by
  intro p n f b R hp hn hR ha hv hb
  apply h p n f b hp hn _ _ hb
  · intro z hz
    exact ha z (lt_trans (show ‖z‖ < 1 from hz) hR)
  · intro w z hz hw
    exact hv w z (fun i => lt_trans (show ‖z i‖ < 1 from hz i) hR) hw

theorem extended_iff_conjecture : ExtendedConjecture ↔ Conjecture :=
  ⟨conjecture_of_extended, extended_of_conjecture⟩

end Goodman
end
end
