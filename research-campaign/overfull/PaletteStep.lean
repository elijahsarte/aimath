import Init

/- OpenAI Codex. Scalar steps for the reduction of an odd shore to n colors. -/
namespace Overfull.PaletteStep

theorem largePort (n k p degree : Nat) (large : n + 1 ≤ k)
    (cap : degree + 1 ≤ n) (saturated : p + degree = k) :
    2 ≤ p := by omega

theorem freeNeighbor (j p k degree used : Nat)
    (rank : (j + 1) * p ≤ k) (large : 2 ≤ p)
    (saturated : p + degree = k) (blocked : used < 2*j) :
    used < degree := by
  have h := Nat.mul_le_mul_left j large
  rw [Nat.add_mul, Nat.one_mul] at rank
  omega

theorem sameSupport (p : Nat) (large : 2 ≤ p) : 0 < p - 1 := by omega

/-- s=t+4. Here q ≥ s+2 suffices for all even sets except pairs
and the complement of one vertex. -/
theorem evenClique (t q : Nat) (large : t+6 ≤ q) :
    (t+4)*(t+3) + 2*q ≤ (t+4)*q := by
  have h := Nat.mul_le_mul_left (t+2) large
  simp only [Nat.add_mul, Nat.mul_add] at h ⊢
  omega

/-- Deleting any edge in the large even clique makes its port test automatic. -/
theorem largeClique (t q edges : Nat) (large : t+3 ≤ q)
    (missing : 2*edges + 2 ≤ (t+2)*(t+1)) :
    2*edges + 2*q ≤ (t+2)*q := by
  have h := Nat.mul_le_mul_left t large
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at h missing ⊢
  omega

#print axioms largePort
#print axioms freeNeighbor
#print axioms sameSupport
#print axioms evenClique
#print axioms largeClique
end Overfull.PaletteStep
