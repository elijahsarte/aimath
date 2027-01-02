module

public import Mathlib

@[expose] public section
namespace BlochStructural

/-- Straight-line homotopies preserve a strict separating half-plane.
This is the scalar part of a boundary-degree certificate, not the argument principle. -/
theorem positive_homotopy (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : 0 < (1-t)*a+t*b := by
  have h : 0 < min a b := lt_min ha hb
  have h1 : 0 ≤ (1-t)*(a-min a b) := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (min_le_left _ _))
  have h2 : 0 ≤ t*(b-min a b) := mul_nonneg ht (sub_nonneg.mpr (min_le_right _ _))
  linarith [show (1-t)*a+t*b = min a b + (1-t)*(a-min a b) + t*(b-min a b) by ring]

/-- Uniform perturbations preserve a positive boundary margin. -/
theorem boundary_margin (p f w : ℂ) (R e : ℝ)
    (hp : R + e < ‖p-w‖) (he : ‖f-p‖ ≤ e) : R < ‖f-w‖ := by
  have h := norm_add_le (p-f) (f-w)
  have he' : ‖p-f‖ ≤ e := by rw [norm_sub_rev]; exact he
  have hsum : p-f+(f-w) = p-w := by ring
  rw [hsum] at h
  linarith

#print axioms positive_homotopy
#print axioms boundary_margin
end BlochStructural
