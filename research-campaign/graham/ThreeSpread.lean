import Init

namespace Graham.ThreeSpread

theorem reverseRoutes {α : Type} (rx sx ry sy : α)
    (_hx : rx ≠ sx) (hy : ry ≠ sy) :
    rx ≠ sy ∨ (rx = sy ∧ ry ≠ rx) := by
  by_cases h : rx = sy
  · exact Or.inr ⟨h, h.symm ▸ hy⟩
  · exact Or.inl h

theorem stock (zSites blockedZ aBlocks bBlocks zHole : Nat)
    (spread : 2 ≤ zSites)
    (a : 1 ≤ aBlocks) (b : 1 ≤ bBlocks)
    (budget : blockedZ + aBlocks + bBlocks + zHole ≤ 3) :
    blockedZ < zSites ∧
    (zHole = 1 → blockedZ = 0 ∧ aBlocks = 1 ∧ bBlocks = 1) := by
  omega

theorem relay (n receipts direct : Nat)
    (rounding : n ≤ 2*receipts)
    (offers : 5 ≤ n + 2*direct) :
    2 ≤ (1+receipts+direct)/2 := by omega

#print axioms reverseRoutes
#print axioms stock
#print axioms relay
end Graham.ThreeSpread
