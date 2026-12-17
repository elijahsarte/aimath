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

/-- Charge a whole bundle of alternative paths to one first neighbor. -/
theorem half_charge (b t : Nat) :
    2*((b+1)/2) + t ≤ 2+2*((b+t)/2) := by omega

/-- A branch with private leaves needs at most one additional unit,
regardless of how many private leaves it has. -/
theorem branch_budget (g B T E c : Nat) (small : c+E ≤ 1)
    (half : 2*B+T ≤ 2*g+2*E)
    (full : B+T ≤ g+2*E) :
    2*(B+c)+T ≤ 2*(g+1) ∧ B+c+T ≤ g+2 := by omega

theorem joint_capacity (B1 B2 L g1 g2 h1 h2 t1 t2 n : Nat)
    (first : B1+t1 ≤ g1+2*h1)
    (second : 2*B2+t2 ≤ 2*(g2+h2))
    (count : 2*L ≤ 2*t1+t2)
    (order : 1+g1+g2+h1+h2 ≤ n) :
    B1+B2+L+1 ≤ n+h1 := by omega

#print axioms half_charge
#print axioms branch_budget
#print axioms joint_capacity

/-- A saturated gateway needs at least two incoming tokens to have
two units of surplus. A token with an alternative in the same branch
then forces a compensating vacancy at the alternative. -/
theorem redirect (b t other shared : Nat)
    (full : b+t ≤ 3) (small : shared ≤ 1)
    (reroute : shared < t → b+t = 3 → other+1 < 2) :
    (b+1)/2 + t ≤ 2 ∨ (b+t = 3 ∧ other = 0) := by omega

theorem adaptive_budget (B T g shared : Nat)
    (full : B+T ≤ g+2)
    (reroute : shared ≤ 1 → B+T ≤ g+1) :
    2*B+2*T ≤ 2*(g+1)+shared := by omega

#print axioms redirect
#print axioms adaptive_budget

/-- Every inward packet of cost above four requires a hole on each
of the disjoint shortest paths from a deep source. At cost eight
the particular path of dependence needs a second hole. -/
theorem disjoint_price (m h d gap : Nat)
    (positive : 1 ≤ h) (bound : m ≤ 8)
    (cover : 4 < m → d+1 ≤ h) (extra : 8 = m → d+2 ≤ h)
    (route : d+gap ≥ 4) :
    m ≤ h+gap+2 ∨ (h = 1 ∧ gap = 0 ∧ m = 4) := by
  omega

#print axioms disjoint_price
end GatewayCapacity

namespace GatewayCapacity

/-- For h holes (including the root), detour length at most h+gap+1
pays for a pair and all the intermediate occupied sites. -/
theorem detour_price (m h gap : Nat) (bound : m ≤ 8)
    (positive : 1 ≤ h) (detour : 2 ≤ h+gap → h+gap ≤ 5 → m ≤ h+gap+2) :
    m ≤ h+gap+2 ∨ (h = 1 ∧ gap = 0) := by omega

#print axioms detour_price
end GatewayCapacity

namespace GatewayCapacity

theorem four_pairs (q h pairs : Nat) (large : 6 ≤ q)
    (cut : q+1 ≤ h) (rounding : h ≤ 2*pairs) :
    4 ≤ pairs := by omega

theorem tip_split (remote relay : Nat) (count : 4 ≤ remote+relay) :
    4 ≤ remote ∨ 2 ≤ relay ∨ (2 ≤ remote ∧ 1 ≤ relay) := by omega

#print axioms four_pairs
#print axioms tip_split
end GatewayCapacity
