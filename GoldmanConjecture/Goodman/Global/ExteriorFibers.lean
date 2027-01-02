module

public import Goodman.Global.PolynomialFibers
public import Goodman.Global.CollisionFactors

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A finite set of distinct preimages in the unit disk has cardinality at most p. -/
theorem interior_fiber_card_le {p : ℕ} {f : ℂ → ℂ} (hv : AtMostValent p f)
    (w : ℂ) (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ disk ∧ f z = w) : s.card ≤ p := by
  classical
  by_contra hn
  have hsize : p+1 ≤ s.card := by omega
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (by simp)
  let j : Fin (p+1) → Fin s.card := Fin.castLE hsize
  have hj : Function.Injective j := by
    intro a b hab
    exact Fin.ext (congrArg (fun i : Fin s.card => i.val) hab)
  let z : Fin (p+1) → ℂ := fun i => (e.symm (j i)).val
  apply hv w z
  · intro i
    exact (hs _ (e.symm (j i)).property).1
  · intro i
    exact (hs _ (e.symm (j i)).property).2
  · intro a b hab
    apply hj
    apply e.symm.injective
    exact Subtype.ext hab

/-- A full degree-many distinct fiber has at least degree minus p exterior roots.
    Boundary roots count as exterior because valence is on the OPEN disk. -/
theorem exterior_fiber_card_ge {p d : ℕ} {f : ℂ → ℂ} (hv : AtMostValent p f)
    (w : ℂ) (a : Fin d → ℂ) (hi : Function.Injective a)
    (he : ∀ i, f (a i) = w) :
    ∃ s : Finset ℂ, d-p ≤ s.card ∧ ∀ z ∈ s, 1 ≤ ‖z‖ ∧ f z = w := by
  classical
  let A := Finset.univ.image a
  let I := A.filter (fun z => z ∈ disk)
  let E := A \ I
  have hA : A.card = d := by
    calc
      A.card = (Finset.univ : Finset (Fin d)).card :=
        Finset.card_image_of_injective _ hi
      _ = d := by simp
  have hval : ∀ z ∈ A, f z = w := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact he i
  have hI : I.card ≤ p := by
    apply interior_fiber_card_le hv w I
    intro z hz
    exact ⟨(Finset.mem_filter.mp hz).2, hval z (Finset.mem_filter.mp hz).1⟩
  have hsub : I ⊆ A := Finset.filter_subset _ _
  have hcard : E.card + I.card = A.card := Finset.card_sdiff_add_card_eq_card hsub
  refine ⟨E, by omega, ?_⟩
  intro z hz
  have hmem := Finset.mem_sdiff.mp hz
  refine ⟨?_, hval z hmem.1⟩
  apply le_of_not_gt
  intro hlt
  exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hlt⟩)

/-- Remove the exterior roots of a small regular value fiber. The remaining
    polynomial is unconstrained here: deriving sharp coefficient inequalities
    from the simultaneous constraints over all w is the next research target. -/
theorem small_fiber_exterior_factorization (p : ℕ) (P : Polynomial ℂ)
    (hder : P.derivative ≠ 0) (hv : AtMostValent p P.eval) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : ℂ) (s : Finset ℂ) (Q : Polynomial ℂ), ‖w‖ < ε ∧
      P.natDegree-p ≤ s.card ∧ (∀ a ∈ s, 1 ≤ ‖a‖ ∧ P.eval a = w) ∧
      P-C w = (∏ a ∈ s, (X-C a))*Q := by
  classical
  obtain ⟨w, a, hw, hi, he⟩ := polynomial_regular_fibers P hder ε hε
  obtain ⟨s, hs, hroot⟩ := exterior_fiber_card_ge hv w a hi he
  obtain ⟨Q, hQ⟩ := factor_distinct_roots (P-C w) s (by
    intro z hz
    rw [Polynomial.eval_sub, Polynomial.eval_C, (hroot z hz).2, sub_self])
  exact ⟨w, s, Q, hw, hs, hroot, hQ⟩

/-- Each exterior root contributes a normalized factor that is nonzero on
    the open disk, with quantitative lower and upper radial bounds. -/
theorem exterior_normalized_factor_bounds {a z : ℂ} (ha : 1 ≤ ‖a‖) :
    1-‖z‖ ≤ ‖1-z/a‖ ∧ ‖1-z/a‖ ≤ 1+‖z‖ := by
  have ha0 : 0 < ‖a‖ := lt_of_lt_of_le zero_lt_one ha
  have hdiv : ‖z/a‖ ≤ ‖z‖ := by
    rw [norm_div]
    apply (div_le_iff₀ ha0).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (norm_nonneg z)
  have hlow := norm_add_le (1-z/a) (z/a)
  rw [sub_add_cancel, norm_one] at hlow
  have hu := norm_sub_le (1 : ℂ) (z/a)
  rw [norm_one] at hu
  exact ⟨by linarith only [hlow, hdiv], by linarith only [hu, hdiv]⟩

/-- The normalized product of every exterior factor has a two-sided radial
    estimate, uniformly over all admissible polynomial fibers. -/
theorem exterior_normalized_product_bounds (s : Finset ℂ) (z : ℂ)
    (hs : ∀ a ∈ s, 1 ≤ ‖a‖) (hz : ‖z‖ ≤ 1) :
    (1-‖z‖)^s.card ≤ (∏ a ∈ s, ‖1-z/a‖) ∧
      (∏ a ∈ s, ‖1-z/a‖) ≤ (1+‖z‖)^s.card := by
  constructor
  · calc
      (1-‖z‖)^s.card = ∏ _a ∈ s, (1-‖z‖) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hz)
        (fun a ha => (exterior_normalized_factor_bounds (z := z) (hs a ha)).1)
  · calc
      (∏ a ∈ s, ‖1-z/a‖) ≤ ∏ _a ∈ s, (1+‖z‖) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun a ha => (exterior_normalized_factor_bounds (z := z) (hs a ha)).2)
      _ = _ := by simp

end Goodman
end
end
