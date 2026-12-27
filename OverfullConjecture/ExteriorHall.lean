import Init

namespace ExteriorHall

/-- A cut color occurs once. The number blocked throughout a family
therefore counts the cut edges at its common vertices. -/
inductive Common (d family blocked : Nat) : Prop where
  | emptyCore (none : blocked = 0)
  | star (outsideDegree : Nat) (size : family ≤ outsideDegree)
      (degree : outsideDegree + blocked ≤ d)
  | single (one : family = 1) (internal : Nat)
      (oddBound : internal + blocked + 1 ≤ internal + d)

theorem hallCount {d family blocked : Nat} (size : family ≤ d)
    (core : Common d family blocked) : family ≤ d - blocked := by
  cases core <;> omega

theorem restoreEdge {d u v : Nat} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (low : u + v ≤ d + 1) : (u-1) + (v-1) < d := by omega

theorem residualSize {d t m : Nat} (ht : 2 ≤ t) (large : 3*t ≤ d+5)
    (charge : m * (d+4-2*t) ≤ (t-1)*d) : m ≤ d := by
  have h : (t-1)*m ≤ (t-1)*d := by
    rw [Nat.mul_comm (t-1) m]
    exact Nat.le_trans (Nat.mul_le_mul_left m (by omega : t-1 ≤ d+4-2*t)) charge
  exact Nat.le_of_mul_le_mul_left h (by omega)

end ExteriorHall
