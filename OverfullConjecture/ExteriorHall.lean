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

end ExteriorHall
