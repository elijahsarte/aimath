module

public import BlochFresh.VariationalEnergy

@[expose] public section
open scoped BigOperators
noncomputable section
namespace BlochFresh

/-- Verified signed residual lower bounds and stiffness upper bounds suffice;
no exact solve or exact numerical integration is required. -/
theorem interval_galerkin {ι : Type*} [Fintype ι]
    (E : ℝ) (b lo : ι → ℝ) (M hi : ι → ι → ℝ)
    (hpos : ∀ x : ι → ℝ,
      0 ≤ E - 2 * (∑ i, b i*x i) + ∑ i, ∑ j, x i*M i j*x j)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hb : ∀ i, lo i ≤ b i) (hm : ∀ i j, M i j ≤ hi i j) :
    2 * (∑ i, lo i*x i) - (∑ i, ∑ j, x i*hi i j*x j) ≤ E := by
  have hl : (∑ i, lo i*x i) ≤ ∑ i, b i*x i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hb i) (hx i))
  have hu : (∑ i, ∑ j, x i*M i j*x j) ≤ ∑ i, ∑ j, x i*hi i j*x j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm i j) (hx i)) (hx j)
  linarith [galerkin_certificate E b M hpos x]

/-- The interval trial certificate feeds directly into the global witness
rather than merely reporting an isolated quadratic estimate. -/
theorem interval_energy_witness {ι : Type*} [Fintype ι]
    {f : ℂ → ℂ} {cap AG I G E U : ℝ}
    (hf : Normalized f) (hcap : RadiusCap f cap)
    (hc : 0 < cap) (ha : 0 < AG) (hu : 0 < U)
    (hlog : Real.log (cap/AG) ≤ I+G-E/(2*Real.pi))
    (b lo : ι → ℝ) (M hi : ι → ι → ℝ)
    (hpos : ∀ x : ι → ℝ,
      0 ≤ E - 2 * (∑ i, b i*x i) + ∑ i, ∑ j, x i*M i j*x j)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hb : ∀ i, lo i ≤ b i) (hm : ∀ i j, M i j ≤ hi i j)
    (htarget : I+G-(2*(∑ i, lo i*x i)-(∑ i, ∑ j, x i*hi i j*x j))/(2*Real.pi)
      ≤ Real.log (U/AG)) : UpperWitness U := by
  exact energy_upper_witness hf hcap hc ha hu hlog
    (interval_galerkin E b lo M hi hpos x hx hb hm) htarget

/-- A two-dimensional test shows that keeping cross terms can improve the
best separate test-vector bound. This is an algebraic regression, not a
certified Green integral for the Zhang surface. -/
theorem two_mode_gain (E : ℝ)
    (h : ∀ x y : ℝ, 0 ≤ E - 2*(3*x+4*y) + 2*x^2 + 3*y^2 - x*y) :
    284/23 ≤ E := by
  have htest := h (44/23) (38/23)
  norm_num at htest ⊢
  linarith

#print axioms interval_galerkin
#print axioms interval_energy_witness
#print axioms two_mode_gain
end BlochFresh
