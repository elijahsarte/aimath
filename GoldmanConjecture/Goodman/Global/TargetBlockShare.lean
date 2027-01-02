module

public import Goodman.Global.TargetBlockOrder

@[expose] public section
noncomputable section
namespace Goodman

/-- Clearing the denominators of two shares is equivalent to comparing odds. -/
theorem target_block_share_cross (a b c d : ℝ) (h : a*d ≤ c*b) :
    a*(c+d) ≤ c*(a+b) := by
  nlinarith only [h]

/-- Ordered lower blocks gain a share of their combined majorant at later targets. -/
theorem target_block_share_order (p n t : ℕ) (S T : Finset ℕ) (b : ℕ → ℂ)
    (hS : ∀ k ∈ S, 0 < k) (hT : ∀ l ∈ T, l ≤ p)
    (hST : ∀ k ∈ S, ∀ l ∈ T, k ≤ l) (hn : p < n) :
    targetBlockMajorant p n S b * (targetBlockMajorant p (n+t) S b + targetBlockMajorant p (n+t) T b) ≤
      targetBlockMajorant p (n+t) S b * (targetBlockMajorant p n S b + targetBlockMajorant p n T b) := by
  exact target_block_share_cross _ _ _ _ (target_block_relative_order p n t S T b hS hT hST hn)

/-- The initial adjusted share is a ceiling for the later unadjusted share. -/
theorem target_block_share_ceiling (p n t : ℕ) (S T : Finset ℕ) (b : ℕ → ℂ)
    (hS : ∀ k ∈ S, 0 < k) (hT : ∀ l ∈ T, l ≤ p)
    (hST : ∀ k ∈ S, ∀ l ∈ T, k ≤ l) (hn : p < n) :
    targetBlockMajorant p (n+t) S b * (targetAdjustedBlockMajorant p n S b + targetAdjustedBlockMajorant p n T b) ≤
      targetAdjustedBlockMajorant p n S b * (targetBlockMajorant p (n+t) S b + targetBlockMajorant p (n+t) T b) := by
  exact target_block_share_cross _ _ _ _ (target_block_relative_ceiling p n t S T b hS hT hST hn)

end Goodman
end
end
