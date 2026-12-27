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

/-- In the late rows, a failure forces the last pair at equality.
The weighted cut bound j*(x+y) <= 2*d is supplied by sorting. -/
theorem lateRow {d t i j z : Nat} (large : 2*t ≤ d) (order : j ≤ t)
    (early : 2 ≤ i) (lt : i < j) (budget : j*z ≤ 2*d)
    (fail : d+2 < z+i+j) :
    d = 2*t ∧ j = t ∧ i+1 = j ∧ z = 4 := by
  have lower : 4 ≤ z := by omega
  have extra : 3*(z-4) ≤ j*(z-4) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_sub_left_distrib j z 4] at extra
  omega

theorem earlyRow {d i j z : Nat} (large : 2*j ≤ d)
    (early : 2 ≤ i) (lt : i < j) (budget : i*z ≤ d) :
    z+i+j ≤ d+2 := by
  by_cases small : z ≤ 2
  · omega
  have extra : (i-2)*2 ≤ (i-2)*z :=
    Nat.mul_le_mul_left _ (by omega)
  have base := Nat.mul_le_mul_right z early
  rw [Nat.sub_mul, Nat.sub_mul] at extra
  omega

theorem earlyBoundary {i j z : Nat} (early : 2 ≤ i) (lt : i < j)
    (budget : i*z ≤ 2*j-1) : z+i ≤ j+1 := by
  by_cases small : z ≤ 2
  · omega
  have extra : (i-2)*3 ≤ (i-2)*z :=
    Nat.mul_le_mul_left _ (by omega)
  have base := Nat.mul_le_mul_right z early
  rw [Nat.sub_mul, Nat.sub_mul] at extra
  by_cases two : i = 2
  · subst i
    omega
  omega

theorem lateBoundary {i j z : Nat} (early : 2 ≤ i) (lt : i < j)
    (budget : j*z ≤ 2*(2*j-1)) (fail : j+1 < z+i) :
    i+1 = j ∧ z = 3 := by
  have upper : z < 4 := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left j (by omega : 4 ≤ z)
    omega
  omega

/-- Leave ten vertices for the bipartite list argument. -/
theorem prefixTen {t i z : Nat} (big : 23 ≤ t)
    (row : 3 ≤ i) (room : i+10 ≤ t) (budget : i*z ≤ 2*t-2) :
    i+z ≤ t := by
  by_cases small : z ≤ 10
  · omega
  have extra : (i-3)*11 ≤ (i-3)*z :=
    Nat.mul_le_mul_left _ (by omega)
  have base := Nat.mul_le_mul_right z row
  rw [Nat.sub_mul, Nat.sub_mul] at extra
  omega

theorem lastTen {t z : Nat} (big : 23 ≤ t)
    (budget : (t-8)*z ≤ 2*(2*t-2)) : z ≤ 5 := by
  apply Nat.le_of_not_gt
  intro h
  have := Nat.mul_le_mul_left (t-8) (by omega : 6 ≤ z)
  omega

theorem secondStar {t x y : Nat} (big : 23 ≤ t)
    (budget : 2*x+(t-2)*y ≤ 2*t-2) (fail : t-2 < x+y) :
    x = t-1 ∧ y = 0 := by
  have := Nat.mul_le_mul_right y (by omega : 3 ≤ t-2)
  omega

end ExteriorHall
