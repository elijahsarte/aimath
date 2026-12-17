import Std

/- OpenAI Codex. Ceiling budget for a height-three inward routing network. -/
namespace GatewayCapacity

/-- The middle site’s own ceiling
weight plus its incoming count fits in this allowance. -/
theorem local_budget (stock incoming : Nat) :
    (stock+1)/2 + incoming ≤
      1 + (stock+incoming)/2 + (if incoming = 0 then 0 else (stock+incoming)/2) := by
  split <;> omega

/-- Y counts emitting gateways. S and M count those with incoming
traffic, split by whether they have one or multiple first neighbors. -/
theorem failure_ceiling (n k h Y S M W : Nat)
    (localSum : W+h+1 ≤ n+Y+S+M)
    (disjoint : Y+M ≤ h) (single : S ≤ k) :
    W+1 ≤ n+k := by omega

theorem depth_three_price (p n s h m : Nat) (holes : h+s = n)
    (gap : n+3 ≤ p) (path : m+(2^(3-h+1)-(3-h+2)) ≤ 8) :
    m+s ≤ p+2 := by
  by_cases hh : 3 ≤ h
  · have : 3-h = 0 := by omega
    rw [this] at path
    omega
  have : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases this with e|e|e <;> subst h <;> omega

#print axioms local_budget
#print axioms failure_ceiling
#print axioms depth_three_price
end GatewayCapacity
