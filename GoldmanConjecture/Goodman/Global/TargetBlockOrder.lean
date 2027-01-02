module

public import Goodman.Global.TargetInputCeiling

@[expose] public section
noncomputable section
namespace Goodman

/-- Lift a cross-product inequality to two finite blocks with independent weights. -/
theorem target_finite_block_cross (S T : Finset ℕ) (f F g G w v : ℕ → ℝ)
    (hw : ∀ k ∈ S, 0 ≤ w k) (hv : ∀ l ∈ T, 0 ≤ v l)
    (h : ∀ k ∈ S, ∀ l ∈ T, f k*g l ≤ F k*G l) :
    (∑ k ∈ S, f k*w k)*(∑ l ∈ T, g l*v l) ≤
      (∑ k ∈ S, F k*w k)*(∑ l ∈ T, G l*v l) := by
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  calc
    _ = (f k*g l)*(w k*v l) := by ring
    _ ≤ (F k*G l)*(w k*v l) := mul_le_mul_of_nonneg_right (h k hk l hl) (mul_nonneg (hw k hk) (hv l hl))
    _ = _ := by ring

/-- A partial Goodman majorant, restricted to an arbitrary finite input block. -/
def targetBlockMajorant (p n : ℕ) (S : Finset ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ k ∈ S, D p k n*‖b k‖

/-- Adjusted partial majorant for the same input block. -/
def targetAdjustedBlockMajorant (p n : ℕ) (S : Finset ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ k ∈ S, targetAdjustedWeight p k n*‖b k‖

/-- Lower-index blocks gain relative mass as the target index increases. -/
theorem target_block_relative_order (p n t : ℕ) (S T : Finset ℕ) (b : ℕ → ℂ)
    (hS : ∀ k ∈ S, 0 < k) (hT : ∀ l ∈ T, l ≤ p)
    (hST : ∀ k ∈ S, ∀ l ∈ T, k ≤ l) (hn : p < n) :
    targetBlockMajorant p n S b * targetBlockMajorant p (n+t) T b ≤
      targetBlockMajorant p (n+t) S b * targetBlockMajorant p n T b := by
  unfold targetBlockMajorant
  exact target_finite_block_cross S T (fun k => D p k n) (fun k => D p k (n+t))
    (fun l => D p l (n+t)) (fun l => D p l n) (fun k => ‖b k‖) (fun l => ‖b l‖)
    (fun k _ => norm_nonneg (b k)) (fun l _ => norm_nonneg (b l))
    (fun k hk l hl => d_target_relative_input_order p k l n t (hS k hk) (hST k hk l hl) (hT l hl) hn)

/-- The adjusted initial block ratio bounds the later original block ratio. -/
theorem target_block_relative_ceiling (p n t : ℕ) (S T : Finset ℕ) (b : ℕ → ℂ)
    (hS : ∀ k ∈ S, 0 < k) (hT : ∀ l ∈ T, l ≤ p)
    (hST : ∀ k ∈ S, ∀ l ∈ T, k ≤ l) (hn : p < n) :
    targetBlockMajorant p (n+t) S b * targetAdjustedBlockMajorant p n T b ≤
      targetAdjustedBlockMajorant p n S b * targetBlockMajorant p (n+t) T b := by
  unfold targetBlockMajorant targetAdjustedBlockMajorant
  exact target_finite_block_cross S T (fun k => D p k (n+t)) (fun k => targetAdjustedWeight p k n)
    (fun l => targetAdjustedWeight p l n) (fun l => D p l (n+t)) (fun k => ‖b k‖) (fun l => ‖b l‖)
    (fun k _ => norm_nonneg (b k)) (fun l _ => norm_nonneg (b l))
    (fun k hk l hl => d_target_relative_input_ceiling p k l n t (hS k hk) (hST k hk l hl) (hT l hl) hn)

end Goodman
end
end
