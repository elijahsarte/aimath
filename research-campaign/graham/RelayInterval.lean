import Init

/- OpenAI Codex. Scalar duality for flexible two-gateway routing. -/
namespace Pebbling.RelayInterval

/-- Combining two deficient subsets via their intersection.
The intersection has at least as many relay sites as donors,
and each site supports at least one output. -/
theorem compatible (k s t i u v : Nat)
    (hs : s ≤ k) (ht : t ≤ k) (unionBound : s + t ≤ k + i) (cover : i ≤ u + v) :
    (s - u) + (t - v) ≤ k := by omega

/-- Every integer in the quota interval satisfies both cut families. -/
theorem interval (k p a b : Nat) (hp : p ≤ k) :
    (a ≤ k-p ∧ b ≤ p) ↔ (b ≤ p ∧ p ≤ k-a ∧ a ≤ k) := by omega

/-- Intersect the quota interval with the physical gateway capacities. -/
theorem capped (k a b x y : Nat) (compat : a+b ≤ k) :
    (∃ p q : Nat, p+q=k ∧ p≤x ∧ q≤y ∧ a≤q ∧ b≤p) ↔
      k≤x+y ∧ a≤y ∧ b≤x := by
  constructor
  · rintro ⟨p,q,h⟩
    omega
  · intro h
    exact ⟨max b (k-y), k-max b (k-y), by omega⟩

#print axioms compatible
#print axioms interval
#print axioms capped
end Pebbling.RelayInterval
