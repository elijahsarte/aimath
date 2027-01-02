module

public import Goodman.Global.TargetMomentBridge
public import Goodman.Global.TargetMomentVarianceUpper

@[expose] public section
noncomputable section
namespace Goodman

/-- Sharp endpoint variance control for the common bridge measure. -/
theorem target_bridge_moment_variance_upper (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetBridgeMoment p n (n+t) r b * targetBridgeMoment p n (n+t) (r+2) b -
      targetBridgeMoment p n (n+t) (r+1) b ^ 2 ≤
    (targetBridgeMoment p n (n+t) (r+1) b-targetBridgeMoment p n (n+t) r b)*
      ((p:ℝ)^2*targetBridgeMoment p n (n+t) r b-targetBridgeMoment p n (n+t) (r+1) b) := by
  let w : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^(2*r)*(D p (j+1) n*‖b (j+1)‖)/
    (((n+t : ℕ) : ℝ)^2-((j+1 : ℕ) : ℝ)^2)
  let x : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^2
  have hw (j : ℕ) (hj : j ∈ Finset.range p) : 0 ≤ w j := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hlt : ((j+1 : ℕ) : ℝ) < ((n+t : ℕ) : ℝ) := by exact_mod_cast (show j+1 < n+t by omega)
    have hpos : 0 < ((n+t : ℕ) : ℝ)^2-((j+1 : ℕ) : ℝ)^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hlt) (show 0 < ((n+t : ℕ) : ℝ)+((j+1 : ℕ) : ℝ) by positivity)]
    dsimp only [w]
    exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (d_nonneg p (j+1) n hjp hn) (norm_nonneg _))) hpos.le
  have h0 : (∑ j ∈ Finset.range p, w j) = targetBridgeMoment p n (n+t) r b := rfl
  have h1 : (∑ j ∈ Finset.range p, w j*x j) = targetBridgeMoment p n (n+t) (r+1) b := by
    unfold targetBridgeMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w,x]
    rw [show 2*(r+1)=2*r+2 by omega,pow_add]
    ring
  have h2 : (∑ j ∈ Finset.range p, w j*x j^2) = targetBridgeMoment p n (n+t) (r+2) b := by
    unfold targetBridgeMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w,x]
    rw [show 2*(r+2)=2*r+4 by omega,pow_add]
    ring
  have hx (j : ℕ) (hj : j ∈ Finset.range p) : (1:ℝ) ≤ x j ∧ x j ≤ (p:ℝ)^2 := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hk : ((j+1 : ℕ) : ℝ) ≤ (p:ℝ) := by exact_mod_cast hjp
    have hk1 : (1:ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    dsimp only [x]
    exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) (show 0 ≤ ((j+1 : ℕ) : ℝ)+1 by positivity)],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ (p:ℝ)+((j+1 : ℕ) : ℝ) by positivity)]⟩
  have h := finite_weighted_variance_upper p w x 1 ((p:ℝ)^2) hw hx
  dsimp only at h
  rw [h0,h1,h2,one_mul] at h
  exact h

/-- Quantitative upper bound on the target-to-target moment mean gap. -/
theorem target_moment_transport_gap_upper (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetWeightMoment p n (r+1) b*targetWeightMoment p (n+t) r b-
      targetWeightMoment p n r b*targetWeightMoment p (n+t) (r+1) b ≤
    targetAdjustedGrowth p n t*(((n+t : ℕ) : ℝ)^2-(n : ℝ)^2)*
      ((targetBridgeMoment p n (n+t) (r+1) b-targetBridgeMoment p n (n+t) r b)*
      ((p:ℝ)^2*targetBridgeMoment p n (n+t) r b-targetBridgeMoment p n (n+t) (r+1) b)) := by
  rw [target_moment_transport_variance p n r t b hn]
  have hm : (n:ℝ) ≤ ((n+t : ℕ):ℝ) := by exact_mod_cast (show n ≤ n+t by omega)
  have hsq : 0 ≤ ((n+t : ℕ):ℝ)^2-(n:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ ((n+t : ℕ):ℝ)+(n:ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left (target_bridge_moment_variance_upper p n r t b hn)
    (mul_nonneg (target_adjusted_growth_nonneg p n t hn) hsq)

end Goodman
end
end
