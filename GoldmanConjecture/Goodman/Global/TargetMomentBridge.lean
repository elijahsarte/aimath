module

public import Goodman.Global.TargetMomentTargetOrder

@[expose] public section
noncomputable section
namespace Goodman

/-- Auxiliary measure with both target denominators retained. -/
def targetBridgeMoment (p n m r : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range p, ((j+1 : ℕ) : ℝ)^(2*r)*(D p (j+1) n*‖b (j+1)‖)/
    ((m : ℝ)^2-((j+1 : ℕ) : ℝ)^2)

theorem target_bridge_moment_step (p n m r : ℕ) (b : ℕ → ℂ) (hm : p < m) :
    (m : ℝ)^2*targetBridgeMoment p n m r b-targetBridgeMoment p n m (r+1) b =
      targetWeightMoment p n r b := by
  unfold targetBridgeMoment targetWeightMoment
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjp := Finset.mem_range.mp hj
  have hlt : ((j+1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (show j+1 < m by omega)
  have hpos : 0 < (m : ℝ)^2-((j+1 : ℕ) : ℝ)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hlt) (show 0 < (m : ℝ)+((j+1 : ℕ) : ℝ) by positivity)]
  rw [show 2*(r+1)=2*r+2 by omega,pow_add]
  field_simp [ne_of_gt hpos]

/-- Exact common growth carries the same bridge measure to the later target. -/
theorem target_bridge_moment_transport (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetWeightMoment p (n+t) r b = targetAdjustedGrowth p n t*
      ((n : ℝ)^2*targetBridgeMoment p n (n+t) r b-targetBridgeMoment p n (n+t) (r+1) b) := by
  unfold targetBridgeMoment targetWeightMoment
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
  have hlt : ((j+1 : ℕ) : ℝ) < ((n+t : ℕ) : ℝ) := by exact_mod_cast (show j+1 < n+t by omega)
  have hpos : 0 < ((n+t : ℕ) : ℝ)^2-((j+1 : ℕ) : ℝ)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hlt) (show 0 < ((n+t : ℕ) : ℝ)+((j+1 : ℕ) : ℝ) by positivity)]
  have h := target_adjusted_iterated p (j+1) n t (by omega) hjp hn
  unfold targetAdjustedWeight at h
  have hweight : D p (j+1) (n+t) =
      (targetAdjustedGrowth p n t*(D p (j+1) n*((n : ℝ)^2-((j+1 : ℕ) : ℝ)^2)))/
        (((n+t : ℕ) : ℝ)^2-((j+1 : ℕ) : ℝ)^2) :=
    (eq_div_iff (ne_of_gt hpos)).2 h
  rw [hweight,show 2*(r+1)=2*r+2 by omega,pow_add]
  ring

/-- The entire target-to-target mean gap is exactly a scaled bridge variance. -/
theorem target_moment_transport_variance (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetWeightMoment p n (r+1) b*targetWeightMoment p (n+t) r b-
      targetWeightMoment p n r b*targetWeightMoment p (n+t) (r+1) b =
    targetAdjustedGrowth p n t*(((n+t : ℕ) : ℝ)^2-(n : ℝ)^2)*
      (targetBridgeMoment p n (n+t) r b*targetBridgeMoment p n (n+t) (r+2) b-
        targetBridgeMoment p n (n+t) (r+1) b^2) := by
  rw [← target_bridge_moment_step p n (n+t) r b (by omega),
      ← target_bridge_moment_step p n (n+t) (r+1) b (by omega),
      target_bridge_moment_transport p n r t b hn,
      target_bridge_moment_transport p n (r+1) t b hn]
  ring

/-- Bridge moments are log-convex for every later target, including zero mass. -/
theorem target_bridge_moment_log_convex (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetBridgeMoment p n (n+t) (r+1) b ^ 2 ≤
      targetBridgeMoment p n (n+t) r b * targetBridgeMoment p n (n+t) (r+2) b := by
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
  have h := finite_weighted_variance_nonneg p w x hw
  rw [h0,h1,h2] at h
  exact h

end Goodman
end
end
