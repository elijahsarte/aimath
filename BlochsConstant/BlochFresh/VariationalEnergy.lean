module

public import BlochFresh.Core
public import BlochFresh.StructuralUpper

@[expose] public section
open scoped BigOperators
noncomputable section
namespace BlochFresh

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Arbitrary finite-element trial vectors are allowed; the energy is not
    discarded. This follows from positivity of the actual bilinear form. -/
theorem trial_energy (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (symm : ∀ x y, A x y = A y x) (pos : ∀ x, 0 ≤ A x x)
    (v w : V) : 2 * A v w - A w w ≤ A v v := by
  have h := pos (v-w)
  simp only [map_sub, LinearMap.sub_apply] at h
  rw [symm w v] at h
  linarith

/-- A residual functional supplied by the weak Green equation. -/
theorem weak_residual_bound (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (symm : ∀ x y, A x y = A y x) (pos : ∀ x, 0 ≤ A x x)
    (v w : V) (res : V →ₗ[ℝ] ℝ) (weak : ∀ x, A v x = res x) :
    2 * res w - A w w ≤ A v v := by
  have h := trial_energy A symm pos v w
  rw [weak w] at h
  exact h

/-- The whole trial space may be optimized simultaneously. An approximate
    solution is enough: no exact inversion of the stiffness matrix is needed. -/
theorem galerkin_certificate {ι : Type*} [Fintype ι]
    (E : ℝ) (b : ι → ℝ) (M : ι → ι → ℝ)
    (hpos : ∀ x : ι → ℝ,
      0 ≤ E - 2 * (∑ i, b i*x i) + ∑ i, ∑ j, x i*M i j*x j)
    (x : ι → ℝ) :
    2 * (∑ i, b i*x i) - (∑ i, ∑ j, x i*M i j*x j) ≤ E := by
  linarith [hpos x]

/-- Exact matrix solve gives b dot x as a lower bound; positive definiteness
    is not necessary if the displayed linear system has a solution. -/
theorem galerkin_solved {ι : Type*} [Fintype ι]
    (E : ℝ) (b : ι → ℝ) (M : ι → ι → ℝ)
    (hpos : ∀ x : ι → ℝ,
      0 ≤ E - 2 * (∑ i, b i*x i) + ∑ i, ∑ j, x i*M i j*x j)
    (x : ι → ℝ) (solve : ∀ i, (∑ j, M i j*x j) = b i) :
    (∑ i, b i*x i) ≤ E := by
  have heq : (∑ i, ∑ j, x i*M i j*x j) = ∑ i, b i*x i := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      (∑ j, x i*M i j*x j) = ∑ j, x i*(M i j*x j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = x i*(∑ j, M i j*x j) := (Finset.mul_sum _ _ _).symm
      _ = b i*x i := by rw [solve i]; ring
  have h := galerkin_certificate E b M hpos x
  rw [heq] at h
  linarith

/-- Convert a certified energy gain into a genuine global witness, provided
    the Green comparison and the unnormalized geometric cap are established.
    E is the unscaled energy; division by 2π is retained. -/
theorem energy_upper_witness {f : ℂ → ℂ} {cap AG I G E gain U : ℝ}
    (hf : Normalized f) (hcap : RadiusCap f cap)
    (hc : 0 < cap) (ha : 0 < AG) (hu : 0 < U)
    (hlog : Real.log (cap/AG) ≤ I+G-E/(2*Real.pi))
    (hgain : gain ≤ E)
    (htarget : I+G-gain/(2*Real.pi) ≤ Real.log (U/AG)) : UpperWitness U := by
  have hd : 0 < 2*Real.pi := by positivity
  have hdiv := div_le_div_of_nonneg_right hgain (le_of_lt hd)
  have hle : Real.log (cap/AG) ≤ Real.log (U/AG) := by linarith
  have hratio : cap/AG ≤ U/AG :=
    (Real.log_le_log_iff (div_pos hc ha) (div_pos hu ha)).mp hle
  have hfinal : cap ≤ U := by
    calc
      cap ≤ U / AG * AG := (div_le_iff₀ ha).mp hratio
      _ = U := by field_simp [ne_of_gt ha]
  exact ⟨f, hf, fun r hr => le_trans (hcap r hr) hfinal⟩

#print axioms trial_energy
#print axioms weak_residual_bound
#print axioms galerkin_solved
#print axioms energy_upper_witness
end BlochFresh
