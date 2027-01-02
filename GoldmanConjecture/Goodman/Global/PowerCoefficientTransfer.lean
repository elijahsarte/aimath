module

public import Goodman.Global.PowerValenceExact
public import Goodman.Algebra.InterpolationWeights

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- The diagonal Goodman weight dominates the ratio of the target index to
    the valence. This comparison holds for all positive p and all n>p. -/
theorem diagonal_weight_ge_ratio (p n : ℕ) (hp : 0 < p) (hn : p < n) :
    (n : ℝ)/p ≤ D p p n := by
  have he := oddBasis_eq_signed_D p p n hp le_rfl hn
  simp only [Nat.sub_self,pow_zero,one_mul] at he
  rw [← he]
  unfold oddBasis
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hnpr : (p : ℝ) < n := by exact_mod_cast hn
  have hprod : (1 : ℝ) ≤ ∏ j ∈ (Finset.range p).erase (p-1),
      (((n : ℝ)^2-((j+1 : ℕ) : ℝ)^2)/((p : ℝ)^2-((j+1 : ℕ) : ℝ)^2)) := by
    calc
      (1 : ℝ) = ∏ _j ∈ (Finset.range p).erase (p-1), (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀
        · intro j hj
          exact zero_le_one
        · intro j hj
          have hjp : j+1 < p := by
            have h := Finset.mem_erase.mp hj
            have hm := Finset.mem_range.mp h.2
            omega
          have hjr : ((j+1 : ℕ) : ℝ) < p := by exact_mod_cast hjp
          have hj0 : 0 ≤ ((j+1 : ℕ) : ℝ) := by positivity
          have hd : 0 < (p : ℝ)^2-((j+1 : ℕ) : ℝ)^2 := by
            nlinarith only [mul_pos (sub_pos.mpr hjr) (add_pos_of_pos_of_nonneg hpr hj0)]
          apply (le_div_iff₀ hd).2
          nlinarith only [mul_pos (sub_pos.mpr hnpr) (add_pos (lt_trans hpr hnpr) hpr)]
  calc
    (n : ℝ)/p = (n : ℝ)/p * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The diagonal term is the only surviving initial coefficient for a
    power-symmetric coefficient sequence. -/
theorem power_sparse_bound_eq (p n : ℕ) (hp : 0 < p) (b : ℕ → ℂ)
    (hs : ∀ j, ¬ p ∣ j → b j = 0) : bound p n b = D p p n*‖b p‖ := by
  unfold bound
  rw [Finset.sum_eq_single_of_mem (p-1) (Finset.mem_range.mpr (by omega))]
  · rw [show p-1+1 = p by omega]
  · intro j hj hne
    have hjp : j+1 < p := by have h := Finset.mem_range.mp hj; omega
    have hnd : ¬ p ∣ j+1 := by
      intro hd
      have hh := Nat.le_of_dvd (by omega : 0 < j+1) hd
      omega
    rw [hs _ hnd,norm_zero,mul_zero]

/-- Conditional coefficient transfer: any linear Bieberbach row on the
    reduced power series implies the Goodman rows at every index. No
    degree assumption is made. The linear bound is an explicit premise. -/
theorem power_sparse_goodman_of_linear_bound (p n : ℕ) (hp : 0 < p) (hn : p < n)
    (b : ℕ → ℂ) (hs : ∀ j, ¬ p ∣ j → b j = 0)
    (hlin : ∀ k, 1 < k → ‖b (p*k)‖ ≤ (k : ℝ)*‖b p‖) : ‖b n‖ ≤ bound p n b := by
  rw [power_sparse_bound_eq p n hp b hs]
  by_cases hd : p ∣ n
  · obtain ⟨k,hk⟩ := hd
    have hk1 : 1 < k := by
      by_contra h
      have hh := Nat.mul_le_mul_left p (le_of_not_gt h)
      rw [mul_one,← hk] at hh
      omega
    have hratio : (n : ℝ)/p = k := by
      rw [hk,Nat.cast_mul]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [mul_comm, mul_div_cancel_right₀ _ hp0]
    have hw := diagonal_weight_ge_ratio p n hp hn
    rw [hratio] at hw
    rw [hk]
    exact (hlin k hk1).trans (mul_le_mul_of_nonneg_right (by rw [← hk]; exact hw) (norm_nonneg _))
  · rw [hs n hd,norm_zero]
    exact mul_nonneg (d_nonneg p p n le_rfl hn) (norm_nonneg _)

end Goodman
end
end
