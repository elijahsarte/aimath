import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- OpenAI Codex. A second derivative comparison restricted to low values. -/
namespace BlochResearch
open Set

/-- An interior negative excursion would be concave between nonnegative endpoints. -/
theorem low_barrier {g : ℝ → ℝ} {a b : ℝ}
    (h : Differentiable ℝ g) (h' : Differentiable ℝ (deriv g))
    (ha : 0 ≤ g a) (hb : 0 ≤ g b)
    (hd : ∀ y ∈ Ioo a b, g y < 0 → deriv (deriv g) y ≤ 0) :
    ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  have closed : IsClosed {y | 0 ≤ g y} := isClosed_le continuous_const h.continuous
  obtain ⟨l, hl⟩ := ((isCompact_Icc : IsCompact (Icc a x)).inter_right closed).exists_isGreatest
    ⟨a, ⟨le_rfl, hx.1⟩, ha⟩
  obtain ⟨r, hr⟩ := ((isCompact_Icc : IsCompact (Icc x b)).inter_right closed).exists_isLeast
    ⟨b, ⟨hx.2, le_rfl⟩, hb⟩
  have hxr : x ∈ Icc l r := ⟨hl.1.1.2, hr.1.1.1⟩
  have hlr := hxr.1.trans hxr.2
  have hc : ConcaveOn ℝ (Icc l r) g := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) h.continuous.continuousOn
      h.differentiableOn h'.differentiableOn
    rw [interior_Icc]
    intro y hy
    apply hd y ⟨hl.1.1.1.trans_lt hy.1, hy.2.trans_le hr.1.1.2⟩
    by_contra! hpos
    rcases le_total y x with hle | hle
    · exact hy.1.not_ge (hl.2 ⟨⟨hl.1.1.1.trans hy.1.le, hle⟩, hpos⟩)
    · exact hy.2.not_ge (hr.2 ⟨⟨hle, hy.2.le.trans hr.1.1.2⟩, hpos⟩)
  exact (le_min hl.1.2 hr.1.2).trans
    (hc.min_le_of_mem_Icc ⟨le_rfl, hlr⟩ ⟨hlr, le_rfl⟩ hxr)

/-- To bound F below by q, compare curvature only where F is below the cutoff. -/
theorem low_curvature_comparison {F q : ℝ → ℝ} {a b C : ℝ}
    (hf : Differentiable ℝ F) (hq : Differentiable ℝ q)
    (hf' : Differentiable ℝ (deriv F)) (hq' : Differentiable ℝ (deriv q))
    (ha : q a ≤ F a) (hb : q b ≤ F b)
    (hcut : ∀ y ∈ Ioo a b, q y ≤ C)
    (hd : ∀ y ∈ Ioo a b, F y < C → deriv (deriv F) y ≤ deriv (deriv q) y) :
    ∀ x ∈ Icc a b, q x ≤ F x := by
  have hsub : deriv (F - q) = deriv F - deriv q := by
    funext y
    exact deriv_sub (hf y) (hq y)
  intro x hx
  apply sub_nonneg.mp
  refine low_barrier (hf.sub hq) (by rw [hsub]; exact hf'.sub hq')
    (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) ?_ x hx
  intro y hy hneg
  rw [hsub, deriv_sub (hf' y) (hq' y)]
  exact sub_nonpos.mpr (hd y hy ((sub_neg.mp hneg).trans_le (hcut y hy)))

/-- Sharp charge on the negative quadratic branch, after multiplication by 2A. -/
theorem low_charge {A u b P t r : ℝ} (hu : u < 0)
    (henergy : t^2 ≤ 2*A*r) (ht : t ≤ P) :
    let x := min P (-(A*b)/u)
    2*A*(u*r+b*t) ≤ u*x^2 + 2*A*b*x := by
  let x := min P (-(A*b)/u)
  have hs : 0 ≤ (x-t)*(A*b+u*x) := by
    rcases le_total P (-(A*b)/u) with h | h
    · dsimp [x]
      rw [min_eq_left h]
      have hp := (le_div_iff_of_neg hu).mp h
      exact mul_nonneg (sub_nonneg.mpr ht) (by linarith)
    · dsimp [x]
      rw [min_eq_right h, mul_div_cancel₀ _ hu.ne, add_neg_cancel, mul_zero]
  have hh := mul_le_mul_of_nonpos_left henergy hu.le
  have he := mul_nonpos_of_nonpos_of_nonneg hu.le (sq_nonneg (x-t))
  change 2*A*(u*r+b*t) ≤ u*x^2 + 2*A*b*x
  linarith only [hs, hh, he]

/-- A rotation of a sampled triple pays exactly the pairwise angular variance. -/
theorem contact_variance {a b c : ℝ} (hs : a + b + c = 1) (x y z : ℝ) :
    let d := a*x + b*y + c*z
    a*(x-d)^2 + b*(y-d)^2 + c*(z-d)^2 =
      a*b*(x-y)^2 + a*c*(x-z)^2 + b*c*(y-z)^2 := by
  have hc : c = 1 - a - b := by linarith
  rw [hc]
  dsimp
  ring

/-- A uniformly priced triple compared to three quadratic contact bounds. -/
theorem contact_price {a b c x y z m K P : ℝ} {A B C : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hA : ∀ r, A r ≤ m + K*r^2/2)
    (hB : ∀ r, B r ≤ m + K*r^2/2)
    (hC : ∀ r, C r ≤ m + K*r^2/2)
    (hp : ∀ d, P ≤ a*A (x-d) + b*B (y-d) + c*C (z-d)) :
    P - K*(a*b*(x-y)^2 + a*c*(x-z)^2 + b*c*(y-z)^2)/2 ≤ m := by
  let d := a*x + b*y + c*z
  have h := (hp d).trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (hA (x-d)) ha)
      (mul_le_mul_of_nonneg_left (hB (y-d)) hb))
    (mul_le_mul_of_nonneg_left (hC (z-d)) hc))
  have hv : a*(x-d)^2 + b*(y-d)^2 + c*(z-d)^2 =
      a*b*(x-y)^2 + a*c*(x-z)^2 + b*c*(y-z)^2 :=
    contact_variance hs x y z
  rw [← hv]
  linarith only [h, congrArg (fun t => t*m) hs]

#print axioms contact_variance
#print axioms contact_price
#print axioms low_charge
#print axioms low_barrier
#print axioms low_curvature_comparison
end BlochResearch
