module

public import BlochFresh.Core
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
open Filter Set
open scoped Topology BigOperators
noncomputable section
namespace BlochFresh

/-- The output of counting roots with multiplicity one in an open source domain. -/
def SimpleFiber (f : ℂ → ℂ) (U : Set ℂ) (w : ℂ) : Prop :=
  ∃ z, z ∈ U ∧ f z = w ∧ deriv f z ≠ 0 ∧
    ∀ x, x ∈ U → f x = w → x = z

/-- A total multiplicity of one implies a single simple root, without assuming
    that f is injective on the source domain. -/
theorem simpleFiber_of_count (f : ℂ → ℂ) (U : Set ℂ) (w : ℂ)
    (S : Finset ℂ) (m : ℂ → ℕ)
    (roots : ∀ z, z ∈ S ↔ z ∈ U ∧ f z = w)
    (positive : ∀ z ∈ S, 0 < m z)
    (simple : ∀ z ∈ S, m z = 1 → deriv f z ≠ 0)
    (total : ∑ z ∈ S, m z = 1) : SimpleFiber f U w := by
  classical
  have hn : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at total
  obtain ⟨z, hz⟩ := hn
  have hle : m z ≤ ∑ x ∈ S, m x :=
    Finset.single_le_sum (f := m) (fun x _ => Nat.zero_le (m x)) hz
  have hz1 : m z = 1 := by have := positive z hz; omega
  refine ⟨z, ((roots z).mp hz).1, ((roots z).mp hz).2, simple z hz hz1, ?_⟩
  intro x hx hfx
  have hxs : x ∈ S := (roots x).mpr ⟨hx, hfx⟩
  by_contra hne
  have hxE : x ∈ S.erase z := Finset.mem_erase.mpr ⟨hne, hxs⟩
  have hxl : m x ≤ ∑ y ∈ S.erase z, m y :=
    Finset.single_le_sum (f := m) (fun y _ => Nat.zero_le (m y)) hxE
  have hsum := Finset.sum_erase_add S m hz
  have hxp := positive x hxs
  omega

/-- Construct the actual holomorphic inverse. The inverse function theorem is
    applied to the chosen root, not assumed as a certificate field. -/
theorem schlicht_of_simpleFibers {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hsub : U ⊆ unitDisk)
    (hana : ∀ z ∈ U, AnalyticAt ℂ f z)
    (fibers : ∀ w ∈ Metric.ball c R, SimpleFiber f U w) : Schlicht f R := by
  classical
  let g : ℂ → ℂ := fun w => if hw : w ∈ Metric.ball c R then
    Classical.choose (fibers w hw) else 0
  have hg : ∀ w ∈ Metric.ball c R, g w ∈ U ∧ f (g w) = w ∧
      deriv f (g w) ≠ 0 ∧ ∀ x, x ∈ U → f x = w → x = g w := by
    intro w hw
    simpa only [g, dite_eq_left hw] using Classical.choose_spec (fibers w hw)
  refine ⟨hR, c, g, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨hz, hfz, hnz, _⟩ := hg w hw
    have hd : HasStrictDerivAt f (deriv f (g w)) (g w) :=
      (hana (g w) hz).hasStrictDerivAt
    have hu : ∀ᶠ x in 𝓝 (g w), x ∈ U := hU.mem_nhds hz
    have hfw : f (g w) ∈ Metric.ball c R := by rw [hfz]; exact hw
    have hb : ∀ᶠ x in 𝓝 (g w), f x ∈ Metric.ball c R :=
      hd.hasDerivAt.continuousAt (Metric.isOpen_ball.mem_nhds hfw)
    have hleft : ∀ᶠ x in 𝓝 (g w), g (f x) = x := by
      filter_upwards [hu, hb] with x hx hfx
      exact ((hg (f x) hfx).2.2.2 x hx rfl).symm
    have hi := hd.to_local_left_inverse hnz hleft
    rw [hfz] at hi
    exact hi.hasDerivAt.differentiableAt.differentiableWithinAt
  · intro w hw
    exact hsub (hg w hw).1
  · intro w hw
    exact (hg w hw).2.1

/-- Restrict a proven inverse disk, retaining the same inverse. -/
theorem schlicht_shrink {f : ℂ → ℂ} {r R : ℝ} (h : Schlicht f R)
    (hr : 0 < r) (hle : r ≤ R) : Schlicht f r := by
  obtain ⟨_, c, g, hd, hm, hi⟩ := h
  have hs : Metric.ball c r ⊆ Metric.ball c R := Metric.ball_subset_ball hle
  exact ⟨hr, c, g, hd.mono hs, fun z hz => hm (hs hz), fun z hz => hi z (hs hz)⟩

#print axioms simpleFiber_of_count
#print axioms schlicht_of_simpleFibers
#print axioms schlicht_shrink
end BlochFresh
