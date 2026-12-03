module

public import Goodman.Global.PolynomialFibers

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Every nonzero interior target has m distinct m-th roots in the disk. -/
theorem power_fiber_disk (m : ℕ) (hm : 0 < m) {u : ℂ}
    (hu : u ≠ 0) (hu1 : ‖u‖ < 1) :
    ∃ a : Fin m → ℂ, Function.Injective a ∧
      ∀ i, a i ∈ disk ∧ a i ^ m = u := by
  have hcast : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  obtain ⟨a, hi, he⟩ := enumerate_separable_fiber (X^m : Polynomial ℂ) u m
    (by simp) (Polynomial.separable_X_pow_sub_C u hcast hu)
  refine ⟨a, hi, fun i => ?_⟩
  have hp : a i ^ m = u := by simpa only [Polynomial.eval_pow, Polynomial.eval_X] using he i
  refine ⟨?_, hp⟩
  change ‖a i‖ < 1
  by_contra hn
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_gt hn) m
  have hnorm : ‖a i‖^m = ‖u‖ := by rw [← norm_pow, hp]
  rw [one_pow, hnorm] at hh
  exact (not_lt_of_ge hh) hu1

/-- A function with valence strictly below m cannot be constant on any
    complete nonzero interior power fiber. -/
theorem rotational_fiber_obstruction {p m : ℕ} {f : ℂ → ℂ} (hpm : p < m)
    (hv : AtMostValent p f) {u w : ℂ} (hu : u ≠ 0) (hu1 : ‖u‖ < 1)
    (he : ∀ z : ℂ, z^m = u → f z = w) : False := by
  obtain ⟨a, hi, ha⟩ := power_fiber_disk m (by omega) hu hu1
  have hsize : p+1 ≤ m := by omega
  let j : Fin (p+1) → Fin m := Fin.castLE hsize
  have hj : Function.Injective j := by
    intro i k hik
    exact Fin.ext (congrArg (fun l : Fin m => l.val) hik)
  exact hv w (a ∘ j) (fun i => (ha (j i)).1)
    (fun i => he _ (ha (j i)).2) (hi.comp hj)

/-- For a two-residue function A(z^m)+z^k B(z^m), the nonconstant
    residue factor B has no nonzero interior zero when p<m. A and B need
    not be polynomials or even analytic for this necessary constraint. -/
theorem rotational_residue_nonzero {p m k : ℕ} (hpm : p < m) (A B : ℂ → ℂ)
    (hv : AtMostValent p (fun z => A (z^m) + z^k * B (z^m)))
    {u : ℂ} (hu : u ≠ 0) (hu1 : ‖u‖ < 1) : B u ≠ 0 := by
  intro hb
  apply rotational_fiber_obstruction hpm hv hu hu1 (w := A u)
  intro z hz
  simp [hz, hb]

/-- In the affine nonconstant residue case, this yields a coefficient
    inequality independent of the arbitrary zero-residue function A.
    The nonzero intercept hypothesis is essential to this proof. -/
theorem rotational_affine_bound {p m k : ℕ} (hpm : p < m) (A : ℂ → ℂ)
    (b c : ℂ) (hb : b ≠ 0)
    (hv : AtMostValent p (fun z => A (z^m) + z^k * (b + c * z^m))) :
    ‖c‖ ≤ ‖b‖ := by
  by_contra hn
  have hlt : ‖b‖ < ‖c‖ := lt_of_not_ge hn
  have hc : c ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg b) hlt)
  let u : ℂ := -b/c
  have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hc
  have hu1 : ‖u‖ < 1 := by
    change ‖-b/c‖ < 1
    rw [norm_div, norm_neg]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hc)).2 (by simpa only [one_mul] using hlt)
  have hzero : b + c*u = 0 := by
    dsimp [u]
    have he : c * (-b/c) = -b := by
      rw [mul_comm, div_mul_cancel₀ _ hc]
    rw [he, add_neg_cancel]
  have hne := rotational_residue_nonzero (k := k) hpm A (fun x => b+c*x) hv hu hu1
  exact hne hzero

end Goodman
end
end
