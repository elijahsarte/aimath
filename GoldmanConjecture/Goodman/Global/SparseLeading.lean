module

public import Goodman.Global.PolynomialFibers

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- At-most valence is monotone in the allowed number of distinct preimages. -/
theorem valence_monotone {p q : ℕ} {f : ℂ → ℂ} (hpq : p ≤ q)
    (hv : AtMostValent p f) : AtMostValent q f := by
  intro w a ha he hi
  have hsize : p+1 ≤ q+1 := by omega
  let j : Fin (p+1) → Fin (q+1) := Fin.castLE hsize
  have hj : Function.Injective j := by
    intro i k hik
    exact Fin.ext (congrArg (fun l : Fin (q+1) => l.val) hik)
  exact hv w (a ∘ j) (fun i => ha (j i)) (fun i => he (j i)) (hi.comp hj)

/-- For arbitrary degree above the allowed valence, the leading term
    cannot dominate the sum of all lower coefficients. -/
theorem arbitrary_degree_leading_bound (p N : ℕ) (a : ℕ → ℂ) (hpN : p ≤ N)
    (hv : AtMostValent p (fun z => (∑ j ∈ Finset.range (N+1), a j*z^j) + a (N+1)*z^(N+1))) :
    ‖a (N+1)‖ ≤ ∑ j ∈ Finset.range (N+1), ‖a j‖ :=
  polynomial_leading_bound N a (valence_monotone hpN hv)

/-- If all intermediate coefficients above p vanish, the leading term is
    bounded by just the initial jet, with coefficient weights one, regardless
    of the degree. The constant coefficient is assumed zero. -/
theorem sparse_tail_leading_bound (p N : ℕ) (a : ℕ → ℂ) (hpN : p ≤ N)
    (h0 : a 0 = 0) (htail : ∀ j, p < j → j ≤ N → a j = 0)
    (hv : AtMostValent p (fun z => (∑ j ∈ Finset.range (N+1), a j*z^j) + a (N+1)*z^(N+1))) :
    ‖a (N+1)‖ ≤ ∑ j ∈ Finset.range p, ‖a (j+1)‖ := by
  have h := arbitrary_degree_leading_bound p N a hpN hv
  have he : (∑ j ∈ Finset.range (p+1), ‖a j‖) = ∑ j ∈ Finset.range (N+1), ‖a j‖ := by
    apply Finset.sum_subset
    · exact Finset.range_mono (by omega)
    · intro j hj hnot
      have hjN := Finset.mem_range.mp hj
      have hnp : ¬ j < p+1 := fun hlt => hnot (Finset.mem_range.mpr hlt)
      rw [htail j (by omega) (by omega), norm_zero]
  rw [← he] at h
  have hs : (∑ j ∈ Finset.range (p+1), ‖a j‖) = (∑ j ∈ Finset.range p, ‖a (j+1)‖) := by
    rw [Finset.sum_range_succ']
    simp only [h0, norm_zero, add_zero]
  rw [← hs]
  exact h

end Goodman
end
end
