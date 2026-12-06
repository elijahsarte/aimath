module

public import Goodman.Global.TargetMomentVarianceUpper
public import Goodman.Global.TargetInputOrder

@[expose] public section
noncomputable section
namespace Goodman

/-- Symmetrized cross-mean identity for two finite weight distributions. -/
theorem finite_cross_mean_identity (N : ℕ) (w v x : ℕ → ℝ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x i-x j)*(w i*v j-v i*w j)) =
      2*((∑ i ∈ Finset.range N, w i*x i)*(∑ i ∈ Finset.range N, v i)-
        (∑ i ∈ Finset.range N, w i)*(∑ i ∈ Finset.range N, v i*x i)) := by
  have h (i : ℕ) :
      (∑ j ∈ Finset.range N, (x i-x j)*(w i*v j-v i*w j)) =
        (w i*x i)*(∑ j ∈ Finset.range N, v j)-w i*(∑ j ∈ Finset.range N, v j*x j)-
        (v i*x i)*(∑ j ∈ Finset.range N, w j)+v i*(∑ j ∈ Finset.range N, w j*x j) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∑ i ∈ Finset.range N, ((w i*x i)*(∑ j ∈ Finset.range N, v j)-w i*(∑ j ∈ Finset.range N, v j*x j)-
        (v i*x i)*(∑ j ∈ Finset.range N, w j)+v i*(∑ j ∈ Finset.range N, w j*x j)) := Finset.sum_congr rfl (fun i _ => h i)
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]; ring

/-- Cross-mean monotonicity from pointwise signed cross-product ordering. -/
theorem finite_cross_mean_order (N : ℕ) (w v x : ℕ → ℝ)
    (h : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, 0 ≤ (x i-x j)*(w i*v j-v i*w j)) :
    (∑ i ∈ Finset.range N, w i)*(∑ i ∈ Finset.range N, v i*x i) ≤
      (∑ i ∈ Finset.range N, w i*x i)*(∑ i ∈ Finset.range N, v i) := by
  have hh : 0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (x i-x j)*(w i*v j-v i*w j) := by
    exact Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (h i hi))
  rw [finite_cross_mean_identity] at hh
  linarith only [hh]

/-- The normalized squared-index mean cannot increase at a later target. -/
theorem target_weight_moment_target_order (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetWeightMoment p n r b * targetWeightMoment p (n+t) (r+1) b ≤
      targetWeightMoment p n (r+1) b * targetWeightMoment p (n+t) r b := by
  let f : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^(2*r)*‖b (j+1)‖
  let w : ℕ → ℝ := fun j => D p (j+1) n*f j
  let v : ℕ → ℝ := fun j => D p (j+1) (n+t)*f j
  let x : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^2
  have hf (j : ℕ) : 0 ≤ f j := by dsimp only [f]; positivity
  have hcross (i j : ℕ) (_hi : i ∈ Finset.range p) (hj : j ∈ Finset.range p) (hij : i ≤ j) :
      w i*v j ≤ v i*w j := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have h := d_target_relative_input_order p (i+1) (j+1) n t (by omega) (by omega) hjp hn
    have hh := mul_le_mul_of_nonneg_right h (mul_nonneg (hf i) (hf j))
    dsimp only [w,v]
    nlinarith only [hh]
  have hx (i j : ℕ) (hij : i ≤ j) : x i ≤ x j := by
    have h : ((i+1 : ℕ) : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (show i+1 ≤ j+1 by omega)
    dsimp only [x]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ((i+1 : ℕ) : ℝ)+((j+1 : ℕ) : ℝ) by positivity)]
  have hsign (i : ℕ) (hi : i ∈ Finset.range p) (j : ℕ) (hj : j ∈ Finset.range p) :
      0 ≤ (x i-x j)*(w i*v j-v i*w j) := by
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx i j hij)) (sub_nonpos.mpr (hcross i j hi hj hij))
    · have hh := hcross j i hj hi hji
      exact mul_nonneg (sub_nonneg.mpr (hx j i hji)) (by nlinarith only [hh])
  have hw (m : ℕ) : (∑ j ∈ Finset.range p, D p (j+1) m*f j) = targetWeightMoment p m r b := by
    unfold targetWeightMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    ring
  have hw1 (m : ℕ) : (∑ j ∈ Finset.range p, (D p (j+1) m*f j)*x j) = targetWeightMoment p m (r+1) b := by
    unfold targetWeightMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f,x]
    rw [show 2*(r+1) = 2*r+2 by omega,pow_add]
    ring
  have h := finite_cross_mean_order p w v x hsign
  dsimp only [w,v] at h
  rw [hw n,hw (n+t),hw1 n,hw1 (n+t)] at h
  exact h

end Goodman
end
end
