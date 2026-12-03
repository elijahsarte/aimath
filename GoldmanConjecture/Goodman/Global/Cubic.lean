module

public import Goodman.Core

@[expose] public section
noncomputable section

namespace Goodman

/-- A direct root localization result, independent of the composition approach. -/
theorem quadratic_root_inside (b1 b2 b3 z : ℂ)
    (hdom : ‖b1‖ + ‖b2‖ < ‖b3‖)
    (hroot : b1 + b2*z + b3*z^2 = 0) : z ∈ disk := by
  change ‖z‖ < 1
  by_contra hn
  have hz : 1 ≤ ‖z‖ := le_of_not_gt hn
  have hz2 : ‖z‖ ≤ ‖z‖^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hz) (norm_nonneg z)
    nlinarith [hh]
  have h1 : ‖b1‖ ≤ ‖b1‖*‖z‖^2 := by
    have hh : 1 ≤ ‖z‖^2 := le_trans hz hz2
    simpa using mul_le_mul_of_nonneg_left hh (norm_nonneg b1)
  have h2 : ‖b2‖*‖z‖ ≤ ‖b2‖*‖z‖^2 :=
    mul_le_mul_of_nonneg_left hz2 (norm_nonneg b2)
  have he : b3*z^2 = -(b1+b2*z) := by linear_combination hroot
  have hb : ‖b3‖*‖z‖^2 ≤ ‖b1‖+‖b2‖*‖z‖ := by
    calc
      ‖b3‖*‖z‖^2 = ‖b3*z^2‖ := by rw [norm_mul, norm_pow]
      _ = ‖b1+b2*z‖ := by rw [he, norm_neg]
      _ ≤ ‖b1‖+‖b2‖*‖z‖ := by simpa only [norm_mul] using norm_add_le b1 (b2*z)
  have hlt : (‖b1‖+‖b2‖)*‖z‖^2 < ‖b3‖*‖z‖^2 :=
    mul_lt_mul_of_pos_right hdom (pow_pos (lt_of_lt_of_le zero_lt_one hz) 2)
  rw [add_mul] at hlt
  linarith

/-- At most two distinct preimages excludes a triple of distinct disk points. -/
theorem no_triple {f : ℂ → ℂ} (hv : AtMostValent 2 f)
    (x y z : ℂ) (hx : x ∈ disk) (hy : y ∈ disk) (hz : z ∈ disk)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hfy : f x = f y) (hfz : f x = f z) : False := by
  apply hv (f x) ![x,y,z]
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · intro i
    fin_cases i
    · rfl
    · simpa using hfy.symm
    · simpa using hfz.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Direct bivalent polynomial result for the nondegenerate zero fiber.
    The two distinct nonzero quadratic roots are explicit premises; neither
    their existence nor treatment of repeated roots is claimed here. -/
theorem cubic_bound_distinct_roots (b1 b2 b3 x y : ℂ)
    (hv : AtMostValent 2 (fun z => b1*z+b2*z^2+b3*z^3))
    (hx : b1+b2*x+b3*x^2 = 0) (hy : b1+b2*y+b3*y^2 = 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) :
    ‖b3‖ ≤ ‖b1‖+‖b2‖ := by
  by_contra hn
  have hd : ‖b1‖+‖b2‖ < ‖b3‖ := lt_of_not_ge hn
  have hxD := quadratic_root_inside b1 b2 b3 x hd hx
  have hyD := quadratic_root_inside b1 b2 b3 y hd hy
  have hxv : b1*x+b2*x^2+b3*x^3 = 0 := by linear_combination x*hx
  have hyv : b1*y+b2*y^2+b3*y^3 = 0 := by linear_combination y*hy
  have h0 : (0 : ℂ) ∈ disk := by simp [disk]
  exact no_triple hv 0 x y h0 hxD hyD hx0.symm hy0.symm hxy
    (by simpa using hxv.symm) (by simpa using hyv.symm)

end Goodman

end
end
