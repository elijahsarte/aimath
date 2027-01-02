module

public import Goodman.Global.Cubic

@[expose] public section
noncomputable section

namespace Goodman

open scoped BigOperators

/-- A degree-(p+1) polynomial with a dominant leading term cannot have
    a root outside the disk in any sufficiently small value fiber. -/
theorem dominant_fiber_inside (p : ℕ) (a : ℕ → ℂ) (w z : ℂ)
    (hdom : (∑ j ∈ Finset.range (p+1), ‖a j‖) + ‖w‖ < ‖a (p+1)‖)
    (hroot : (∑ j ∈ Finset.range (p+1), a j * z^j) + a (p+1)*z^(p+1) = w) :
    z ∈ disk := by
  change ‖z‖ < 1
  by_contra hn
  have hz : 1 ≤ ‖z‖ := le_of_not_gt hn
  have hpow : 1 ≤ ‖z‖^(p+1) := by
    simpa only [pow_zero] using (pow_le_pow_right₀ hz (Nat.zero_le (p+1)))
  have hsum : ‖∑ j ∈ Finset.range (p+1), a j*z^j‖ ≤
      (∑ j ∈ Finset.range (p+1), ‖a j‖) * ‖z‖^(p+1) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (p+1), ‖a j*z^j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (p+1), ‖a j‖*‖z‖^(p+1) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz (Nat.le_of_lt (Finset.mem_range.mp hj))) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have he : a (p+1)*z^(p+1) = w - ∑ j ∈ Finset.range (p+1), a j*z^j := by
    exact eq_sub_of_add_eq (by simpa only [add_comm] using hroot)
  have hb : ‖a (p+1)‖ * ‖z‖^(p+1) ≤
      ‖w‖ + (∑ j ∈ Finset.range (p+1), ‖a j‖)*‖z‖^(p+1) := by
    calc
      _ = ‖a (p+1)*z^(p+1)‖ := by rw [norm_mul, norm_pow]
      _ = ‖w - ∑ j ∈ Finset.range (p+1), a j*z^j‖ := by rw [he]
      _ ≤ ‖w‖ + ‖∑ j ∈ Finset.range (p+1), a j*z^j‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right hsum _
  have hw : ‖w‖ ≤ ‖w‖ * ‖z‖^(p+1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (norm_nonneg w)
  have hlt := mul_lt_mul_of_pos_right hdom (lt_of_lt_of_le zero_lt_one hpow)
  rw [add_mul] at hlt
  linarith only [hb, hw, hlt]

/-- No small fiber with p+1 distinct roots can exist under dominance and valence.
    The existence of such a regular fiber must be established separately. -/
theorem dominant_fiber_contradiction (p : ℕ) (a : ℕ → ℂ) (w : ℂ)
    (hv : AtMostValent p (fun z => (∑ j ∈ Finset.range (p+1), a j*z^j) +
      a (p+1)*z^(p+1)))
    (hdom : (∑ j ∈ Finset.range (p+1), ‖a j‖) + ‖w‖ < ‖a (p+1)‖)
    (r : Fin (p+1) → ℂ) (hr : Function.Injective r)
    (he : ∀ i, (∑ j ∈ Finset.range (p+1), a j*(r i)^j) + a (p+1)*(r i)^(p+1) = w) :
    False := by
  exact hv w r (fun i => dominant_fiber_inside p a w (r i) hdom (he i)) he hr

/-- A small regular value property suffices for the stronger polynomial bound.
    This is a restricted reduction, not the general Goodman conjecture. -/
theorem polynomial_bound_of_regular_fibers (p : ℕ) (a : ℕ → ℂ)
    (hv : AtMostValent p (fun z => (∑ j ∈ Finset.range (p+1), a j*z^j) +
      a (p+1)*z^(p+1)))
    (hregular : ∀ ε : ℝ, 0 < ε → ∃ (w : ℂ) (r : Fin (p+1) → ℂ),
      ‖w‖ < ε ∧ Function.Injective r ∧
      ∀ i, (∑ j ∈ Finset.range (p+1), a j*(r i)^j) + a (p+1)*(r i)^(p+1) = w) :
    ‖a (p+1)‖ ≤ ∑ j ∈ Finset.range (p+1), ‖a j‖ := by
  by_contra hn
  have hd := lt_of_not_ge hn
  obtain ⟨w, r, hw, hr, he⟩ := hregular
    (‖a (p+1)‖ - ∑ j ∈ Finset.range (p+1), ‖a j‖) (sub_pos.mpr hd)
  exact dominant_fiber_contradiction p a w hv (by linarith only [hw]) r hr he

end Goodman
end
end
