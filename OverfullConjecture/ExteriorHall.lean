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

/-- Stop before one of four even suffixes. -/
theorem prefixRow {t i z : Nat} (row : 3 ≤ i)
    (room : i+4 ≤ t) (budget : i*z ≤ 2*t-2) :
    i+z ≤ t := by
  by_cases small : z ≤ 4
  · omega
  have extra : (i-2)*5 ≤ (i-2)*z :=
    Nat.mul_le_mul_left _ (by omega)
  have base := Nat.mul_le_mul_right z (by omega : 2 ≤ i)
  rw [Nat.sub_mul, Nat.sub_mul] at extra
  omega

theorem suffixChoice {t a b c d e f g h : Nat} (big : 11 ≤ t)
    (order : b ≤ a)
    (budget : (t-10)*a+a+b+c+d+e+f+g+h ≤ 2*t-2) :
    a+b ≤ 5 ∨ c+d ≤ 4 ∨ e+f ≤ 3 ∨ g+h ≤ 2 := by
  by_cases small : a+b ≤ 5
  · exact Or.inl small
  have := Nat.mul_le_mul_left (t-10) (by omega : 3 ≤ a)
  omega

theorem secondStar {t x y : Nat} (big : 11 ≤ t)
    (budget : 2*x+(t-2)*y ≤ 2*t-2) (fail : t-2 < x+y) :
    x = t-1 ∧ y = 0 := by
  have := Nat.mul_le_mul_right y (by omega : 3 ≤ t-2)
  omega

theorem twelveSuffix {t z : Nat} (big : 28 ≤ t)
    (budget : (t-10)*z ≤ 2*(2*t-3)) : z ≤ 5 := by
  apply Nat.le_of_not_gt
  intro h
  have := Nat.mul_le_mul_left (t-10) (by omega : 6 ≤ z)
  omega

theorem longPrefix {t i z : Nat} (big : 14 ≤ t) (row : 3 ≤ i)
    (room : i+4 ≤ t) (budget : i*z ≤ 2*t-3) :
    i+z ≤ t-1 := by
  by_cases small : z ≤ 3
  · omega
  by_cases three : i = 3
  · subst i
    omega
  by_cases four : i = 4
  · subst i
    omega
  have extra : (i-2)*4 ≤ (i-2)*z :=
    Nat.mul_le_mul_left _ (by omega)
  have base := Nat.mul_le_mul_right z (by omega : 2 ≤ i)
  rw [Nat.sub_mul, Nat.sub_mul] at extra
  omega

theorem twoStars {t x y : Nat} (big : 14 ≤ t)
    (budget : 2*x+(t-2)*y ≤ 2*t-3) (fail : t-3 < x+y) :
    x = t-2 ∧ y = 0 := by
  have := Nat.mul_le_mul_right y (by omega : 4 ≤ t-2)
  omega

theorem suffixMinusThree {t a b c d e f g h j k : Nat} (big : 14 ≤ t)
    (order : b ≤ a)
    (budget : (t-12)*a+a+b+c+d+e+f+g+h+j+k ≤ 2*t-3) :
    a+b ≤ 5 ∨ c+d ≤ 4 ∨ e+f ≤ 3 ∨ g+h ≤ 2 ∨ j+k ≤ 1 := by
  by_cases small : a+b ≤ 5
  · exact Or.inl small
  have := Nat.mul_le_mul_left (t-12) (by omega : 3 ≤ a)
  omega

/-- A suffix of size 2k+6 works at degree 2t-k. -/
theorem linearSuffix {t k z : Nat} (big : 5*k+13 ≤ t)
    (budget : (t-(2*k+4))*z ≤ 2*(2*t-k)) : z ≤ 5 := by
  apply Nat.le_of_not_gt
  intro h
  have := Nat.mul_le_mul_left (t-(2*k+4)) (by omega : 6 ≤ z)
  omega

theorem linearPrefix {t k i z : Nat} (big : 2*k+3 ≤ t)
    (row : 3 ≤ i) (room : i+2*k+4 ≤ t) (budget : i*z ≤ 2*t-k) :
    i+z+k ≤ t+2 := by
  by_cases small : z ≤ k+6
  · omega
  have extra := Nat.mul_le_mul_left (i-3) (by omega : 3 ≤ z)
  have base := Nat.mul_le_mul_right z row
  rw [Nat.sub_mul, Nat.sub_mul] at extra
  omega

theorem linearSecond {t k j x y : Nat} (big : 2*k+4 ≤ t)
    (late : 2*t-k ≤ 2*j) (budget : 2*x+(j-2)*y ≤ 2*t-k)
    (fail : t-k < x+y) : t-k < x ∧ y = 0 := by
  by_cases zero : y = 0
  · omega
  have extra := Nat.mul_le_mul_left (j-4) (by omega : 1 ≤ y)
  have eq : j-2 = j-4+2 := by omega
  rw [eq, Nat.add_mul] at budget
  omega

theorem wideSuffix {t k z : Nat} (big : 16*k+91 ≤ 5*t)
    (budget : (t-(2*k+10))*z ≤ 2*(2*t-k)) : z ≤ 8 := by
  apply Nat.le_of_not_gt
  intro h
  have := Nat.mul_le_mul_left (t-(2*k+10)) (by omega : 9 ≤ z)
  omega

theorem variableSuffix {s k h z : Nat}
    (size : 6*k < s*(h-6))
    (budget : (h+2)*z ≤ 2*(2*(h+2*(k+s+1))-k)) :
    z ≤ s+3 := by
  have room : 6 < h := by
    apply Nat.lt_of_not_ge
    intro le
    rw [Nat.sub_eq_zero_of_le le, Nat.mul_zero] at size
    omega
  have base := Nat.mul_le_mul_left s (Nat.le_of_lt room)
  rw [Nat.mul_sub_left_distrib] at size
  apply Nat.le_of_not_gt
  intro large
  have bad := Nat.mul_le_mul_left (h+2) (by omega : s+4 ≤ z)
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm h s] at bad
  omega

/-- Each failed test charges a different pair of cut degrees. -/
theorem failedCost (rs : List Nat) (base : Nat)
    (fail : ∀ i : Nat, i < rs.length → base+i ≤ rs[i]?.getD 0) :
    rs.length * (2*base+rs.length-1) ≤ 2*rs.sum := by
  induction rs generalizing base with
  | nil => simp
  | cons x xs ih =>
    have first := fail 0 (by simp)
    simp at first
    have rest := ih (base+1) (by
      intro i hi
      have h := fail (i+1) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
    simp only [List.length_cons, List.sum_cons]
    rw [show 2*base+(xs.length+1)-1 = 2*base+xs.length by omega,
        Nat.add_mul, Nat.one_mul]
    rw [show 2*(base+1)+xs.length-1 = 2*base+xs.length+1 by omega,
        Nat.mul_add xs.length _ 1, Nat.mul_one] at rest
    omega

theorem adaptiveSuffix (rs : List Nat) (d : Nat)
    (cut : rs.sum ≤ d) (size : 2*d < rs.length*(rs.length+9)) :
    ∃ i : Nat, i < rs.length ∧ rs[i]?.getD 0 ≤ i+4 := by
  apply Classical.byContradiction
  intro bad
  have h := failedCost rs 5 (by
    intro i hi
    have no : ¬ rs[i]?.getD 0 ≤ i+4 := fun le => bad ⟨i,hi,le⟩
    omega)
  rw [show 2*5+rs.length-1 = rs.length+9 by omega] at h
  omega

theorem splitPalette {k s h x y : Nat} (large : 4 ≤ k)
    (within : x+y ≤ s+3) :
    2*x+2*h+2*(k+s+1-2) < 2*(h+2*(k+s+1))-k ∧
    x+y+2*h+2*(k+s)+(k+s+1) ≤ 2*(h+2*(k+s+1))-k := by omega

theorem midpoint {k h s c : Nat} (positive : 1 ≤ k)
    (budget : (h+(k+s+1)+1)*c ≤ 2*(h+2*(k+s+1))-k) :
    c ≤ 3 := by
  apply Nat.le_of_not_gt
  intro gt
  have := Nat.mul_le_mul_left (h+(k+s+1)+1) (by omega : 4 ≤ c)
  omega

theorem splitCost (rs : List Nat) (d : Nat)
    (cut : 2*rs.sum ≤ d+rs.length+1)
    (size : d+1 < rs.length*(rs.length+2)) :
    ∃ i : Nat, i < rs.length ∧ rs[i]?.getD 0 ≤ i+1 := by
  apply Classical.byContradiction
  intro bad
  have h := failedCost rs 2 (by
    intro i hi
    have no : ¬ rs[i]?.getD 0 ≤ i+1 := fun le => bad ⟨i,hi,le⟩
    omega)
  rw [show 2*2+rs.length-1 = rs.length+2+1 by omega,
      Nat.mul_add rs.length _ 1, Nat.mul_one] at h
  omega

/-- Charge both halves to disjoint blocks of the cut. -/
theorem separatedCost (rs : List Nat) (d : Nat)
    (cut : 2*rs.sum ≤ d+rs.length+4)
    (size : d+4 < rs.length*(rs.length+8)) :
    ∃ i : Nat, i < rs.length ∧ rs[i]?.getD 0 ≤ i+4 := by
  apply Classical.byContradiction
  intro bad
  have h := failedCost rs 5 (by
    intro i hi
    have no : ¬ rs[i]?.getD 0 ≤ i+4 := fun le => bad ⟨i,hi,le⟩
    omega)
  rw [show 2*5+rs.length-1 = rs.length+8+1 by omega,
      Nat.mul_add rs.length _ 1, Nat.mul_one] at h
  omega

theorem oddSeparatedCost (rs : List Nat) (d : Nat)
    (cut : 2*rs.sum ≤ d)
    (size : d < rs.length*(rs.length+9)) :
    ∃ i : Nat, i < rs.length ∧ rs[i]?.getD 0 ≤ i+4 := by
  apply Classical.byContradiction
  intro bad
  have h := failedCost rs 5 (by
    intro i hi
    have no : ¬ rs[i]?.getD 0 ≤ i+4 := fun le => bad ⟨i,hi,le⟩
    omega)
  rw [show 2*5+rs.length-1 = rs.length+9 by omega] at h
  omega

/-- Overlap and the coarse failure bound leave only small lengths. -/
theorem overlapFinite {k t L : Nat} (shape : t ≤ 2*k+2*L+3)
    (overlap : k+3 < 3*L) (coarse : L*(L+2) ≤ 2*t-k+1) :
    L ≤ 10 := by
  apply Nat.le_of_not_gt
  intro large
  have h := Nat.mul_le_mul_left L (by omega : 13 ≤ L+2)
  omega

theorem shortPrefix {t k i z : Nat} (large : 6 ≤ k) (big : 2*k+4 ≤ t)
    (row : 3 ≤ i) (room : i+2*k ≤ t+4) (budget : i*z ≤ 2*t-k) :
    i+z+k ≤ t+2 := by
  by_cases low : z+2 ≤ k
  · omega
  have extra := Nat.mul_le_mul_left (i-3) (by omega : 3 ≤ z)
  have base := Nat.mul_le_mul_right z row
  rw [Nat.sub_mul, Nat.sub_mul] at extra
  omega

theorem shortPalette {k b h x y : Nat} (large : 6 ≤ k)
    (within : x+y+k ≤ b+2) :
    2*x+2*h+2*(b-2) < 2*(h+2*b)-k ∧
    x+y+2*h+2*(b-1)+b ≤ 2*(h+2*b)-k := by omega

theorem shortOverlap {k t L : Nat} (shape : t ≤ 2*k+2*L+3)
    (overlap : k < 3*L+13) (cost : L*(L+8) ≤ 2*t-k+4) :
    L ≤ 9 := by
  apply Nat.le_of_not_gt
  intro large
  have h := Nat.mul_le_mul_left L (by omega : 18 ≤ L+8)
  omega

/-- Necessary two-level cost for a failed suffix test. -/
theorem suffixCost {t b j x y d : Nat} (half : 2*b ≤ t)
    (sorted : y ≤ x) (fails : j ≤ x+y)
    (budget : (t-2*b+1)*x+b*y ≤ d) :
    (t-2*b+1)*max (j-y) y+b*y ≤ d ∧
      (t-b+1)*y ≤ d := by
  have hx : max (j-y) y ≤ x := by omega
  have a := Nat.mul_le_mul_left (t-2*b+1) hx
  have c := Nat.mul_le_mul_left (t-2*b+1) sorted
  rw [show t-b+1 = (t-2*b+1)+b by omega, Nat.add_mul (t-2*b+1) b y]
  exact ⟨Nat.le_trans (Nat.add_le_add_right a _) budget,
    Nat.le_trans (Nat.add_le_add_right c _) budget⟩

/-- Minimum cost at a single failed suffix, with j = 2*q + r. -/
theorem oneSuffixMinimum {a b x y q r : Nat} (bit : r ≤ 1)
    (sorted : y ≤ x) (failed : 2*q+r ≤ x+y) :
    min (a*(2*q+r)) (a*(q+r)+b*q) ≤ a*x+b*y := by
  by_cases h : a ≤ b
  · apply Nat.le_trans (Nat.min_le_left _ _)
    have s := Nat.mul_le_mul_left a failed
    rw [Nat.mul_add a x y] at s
    exact Nat.le_trans s (Nat.add_le_add_left (Nat.mul_le_mul_right y h) _)
  apply Nat.le_trans (Nat.min_le_right _ _)
  have u : q+r ≤ x := by omega
  have v := Nat.mul_le_mul_left b failed
  have w := Nat.mul_le_mul_right (x-(q+r)) (by omega : b ≤ a)
  rw [Nat.mul_sub, Nat.mul_sub] at w
  have ha := Nat.mul_le_mul_left a u
  have hb := Nat.mul_le_mul_left b u
  rw [show 2*q+r = q+r+q by omega, Nat.mul_add, Nat.mul_add b x y] at v
  omega

/-- A unit increase in demand only needs a unit increase in the second floor. -/
theorem unitFloor {x y u v j : Nat} (prev : j ≤ x+y)
    (left : x ≤ u) (right : y ≤ v) (next : j+1 ≤ u+v) :
    y ≤ min v (y+1) ∧ min v (y+1) ≤ v ∧
      j+1 ≤ u + min v (y+1) := by omega

theorem sortedUnitFloor {x y u v j : Nat} (prev : j ≤ x+y)
    (cap : y ≤ j/2) (left : x ≤ u) (right : y ≤ v)
    (sorted : v ≤ u) (next : j+1 ≤ u+v) :
    let z := min (min v (y+1)) ((j+1)/2)
    y ≤ z ∧ z ≤ v ∧ z ≤ y+1 ∧ z ≤ (j+1)/2 ∧ j+1 ≤ u+z := by
  dsimp
  omega

def clipped (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => min (min (v (j+1)) (clipped v j+1)) ((j+1)/2)

theorem clippedSequence (u v : Nat → Nat) (m : Nat)
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (fails : ∀ j, j ≤ m → j ≤ u j + v j)
    (j : Nat) (hj : j ≤ m) :
    clipped v j ≤ v j ∧ clipped v j ≤ j/2 ∧ j ≤ u j + clipped v j ∧
    clipped v (j-1) ≤ clipped v j ∧ clipped v j ≤ clipped v (j-1)+1 := by
  induction j with
  | zero => simp [clipped]
  | succ j ih =>
    obtain ⟨a,b,c,_⟩ := ih (by omega)
    have h := sortedUnitFloor c b (left j hj)
      (Nat.le_trans a (right j hj)) (sorted _ hj) (fails _ hj)
    exact ⟨h.2.1,h.2.2.2.1,h.2.2.2.2,h.1,h.2.2.1⟩

/-- The clipped sequence is the largest admissible unit-step minorant. -/
theorem clippedGreatest (v y : Nat → Nat) (m : Nat)
    (below : ∀ j, j ≤ m → y j ≤ v j)
    (cap : ∀ j, j ≤ m → y j ≤ j/2)
    (step : ∀ j, j < m → y (j+1) ≤ y j+1) :
    ∀ j, j ≤ m → y j ≤ clipped v j := by
  intro j hj
  induction j with
  | zero => exact cap 0 hj
  | succ j ih =>
    rw [clipped]
    have h := ih (by omega)
    have a := below _ hj
    have b := cap _ hj
    have c := step j hj
    omega

/-- Closed characterization of a clipped floor by all earlier ceilings. -/
theorem clippedThreshold (v : Nat → Nat) (m t : Nat) :
    t ≤ clipped v m ↔ t ≤ m/2 ∧
      ∀ i, i ≤ m → t+i ≤ v i+m := by
  induction m generalizing t with
  | zero =>
    simp only [clipped]
    constructor
    · intro h; exact ⟨by omega, fun i hi => by omega⟩
    · intro h; omega
  | succ m ih =>
    rw [clipped]
    constructor
    · intro h
      have prev := (ih (t-1)).mp (by omega)
      refine ⟨by omega, ?_⟩
      intro i hi
      by_cases small : i ≤ m
      · have b := prev.2 i small
        omega
      have eq : i = m+1 := by omega
      subst i
      omega
    · rintro ⟨cap,all⟩
      have last := all (m+1) (Nat.le_refl _)
      have prev : t-1 ≤ clipped v m := by
        apply (ih _).mpr
        refine ⟨by omega, ?_⟩
        intro i hi
        have b := all i (by omega)
        omega
      omega

/-- A shortfall at the last index is witnessed by a single earlier
ceiling or by the half-size bound. -/
theorem clippedShortfall (v : Nat → Nat) (m t : Nat) :
    clipped v m < t ↔ m < 2*t ∨ ∃ i, i ≤ m ∧ v i+m < t+i := by
  constructor
  · intro h
    by_cases small : m < 2*t
    · exact .inl small
    right
    apply Classical.byContradiction
    intro none
    have bound : t ≤ clipped v m := by
      apply (clippedThreshold v m t).mpr
      refine ⟨by omega, ?_⟩
      intro i hi
      have hn : ¬ v i+m < t+i := fun bad => none ⟨i,hi,bad⟩
      omega
    omega
  · intro h
    have cap := (clippedThreshold v m (clipped v m)).mp (Nat.le_refl _)
    rcases h with small | ⟨i,hi,bad⟩
    · omega
    · have b := cap.2 i hi
      omega

/-- A clipped threshold is attained either at the half-size cap
or at an earlier ceiling propagated by unit steps. -/
theorem clippedAttained (v : Nat → Nat) (m : Nat) :
    clipped v m = m/2 ∨ ∃ i, i ≤ m ∧ clipped v m+i = v i+m := by
  have cap := (clippedThreshold v m (clipped v m)).mp (Nat.le_refl _)
  have h := (clippedShortfall v m (clipped v m+1)).mp (Nat.lt_succ_self _)
  rcases h with small | ⟨i,hi,bad⟩
  · left; omega
  · have b := cap.2 i hi
    exact .inr ⟨i,hi,by omega⟩

/-- Perturbing all ceilings by at most k changes the clipped floor by at most k. -/
theorem clippedStability (v w : Nat → Nat) (m k : Nat)
    (le : ∀ i, i ≤ m → v i ≤ w i+k) :
    clipped v m ≤ clipped w m+k := by
  have cap := (clippedThreshold v m (clipped v m)).mp (Nat.le_refl _)
  rcases clippedAttained w m with h | ⟨i,hi,h⟩
  · omega
  · have a := cap.2 i hi
    have b := le i hi
    omega

theorem clippedMeet (v w : Nat → Nat) (m : Nat) :
    clipped (fun i => min (v i) (w i)) m = min (clipped v m) (clipped w m) := by
  let z := fun i => min (v i) (w i)
  have a := clippedStability z v m 0 (by intro i _; unfold z; omega)
  have b := clippedStability z w m 0 (by intro i _; unfold z; omega)
  have c := (clippedThreshold v m (clipped v m)).mp (Nat.le_refl _)
  have d := (clippedThreshold w m (clipped w m)).mp (Nat.le_refl _)
  apply Nat.le_antisymm
  · change clipped z m ≤ _
    omega
  · apply (clippedThreshold _ _ _).mpr
    refine ⟨by omega, ?_⟩
    intro i hi
    have e := c.2 i hi
    have f := d.2 i hi
    omega

/-- Clipping is a projection onto the capped sequences with upward
increments at most one. Downward jumps remain unrestricted. -/
theorem clippedFixed (v : Nat → Nat) :
    clipped v = v ↔ (∀ j, v j ≤ j/2) ∧
      (∀ j, v (j+1) ≤ v j+1) := by
  constructor
  · intro h
    have eq (j : Nat) := congrFun h j
    constructor
    · intro j
      have cap := (clippedThreshold v j (clipped v j)).mp (Nat.le_refl _)
      rw [eq] at cap
      exact cap.1
    · intro j
      have e := eq (j+1)
      rw [clipped, eq j] at e
      omega
  · rintro ⟨cap,step⟩
    funext j
    have a := clippedGreatest v v j (fun _ _ => Nat.le_refl _)
      (fun i _ => cap i) (fun i _ => step i) j (Nat.le_refl _)
    have b := ((clippedThreshold v j (clipped v j)).mp (Nat.le_refl _)).2 j (Nat.le_refl _)
    omega

theorem clippedIdempotent (v : Nat → Nat) : clipped (clipped v) = clipped v := by
  apply (clippedFixed _).mpr
  constructor
  · intro j
    exact ((clippedThreshold v j (clipped v j)).mp (Nat.le_refl _)).1
  · intro j
    rw [clipped]
    omega

/-- Simultaneous lower demands and upper ceilings reduce to
pairwise inequalities on the input sequences. -/
theorem floorFeasible (l v : Nat → Nat) (m : Nat) :
    (∃ y : Nat → Nat, (∀ j, j ≤ m → l j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2) ∧
      (∀ j, j < m → y (j+1) ≤ y j+1)) ↔
    ∀ j, j ≤ m → l j ≤ j/2 ∧ ∀ i, i ≤ j → l j+i ≤ v i+j := by
  constructor
  · rintro ⟨y,bounds,step⟩ j hj
    have h := clippedGreatest v y m (fun i hi => (bounds i hi).2.1)
      (fun i hi => (bounds i hi).2.2) step j hj
    exact (clippedThreshold v j (l j)).mp (Nat.le_trans (bounds j hj).1 h)
  · intro h
    obtain ⟨cap,step⟩ := (clippedFixed _).mp (clippedIdempotent v)
    refine ⟨clipped v, ?_, fun j _ => step j⟩
    intro j hj
    have upper := ((clippedThreshold v j (clipped v j)).mp (Nat.le_refl _)).2 j (Nat.le_refl _)
    exact ⟨(clippedThreshold v j (l j)).mpr (h j hj), by omega, cap j⟩

theorem orderedFloorFeasible (l v : Nat → Nat) (m : Nat)
    (inc : ∀ i, i < m → v i ≤ v (i+1)) :
    (∃ y : Nat → Nat, (∀ j, j ≤ m → l j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2) ∧
      (∀ j, j < m → y j ≤ y (j+1) ∧ y (j+1) ≤ y j+1)) ↔
    ∀ j, j ≤ m → l j ≤ j/2 ∧ ∀ i, i ≤ j → l j+i ≤ v i+j := by
  constructor
  · rintro ⟨y,bounds,step⟩
    exact (floorFeasible l v m).mp ⟨y,bounds,fun j hj => (step j hj).2⟩
  · intro h
    have bounds : ∀ j, j ≤ m → l j ≤ clipped v j ∧ clipped v j ≤ v j ∧ clipped v j ≤ j/2 := by
      intro j hj
      have cap := (clippedThreshold v j (clipped v j)).mp (Nat.le_refl _)
      have upper := cap.2 j (Nat.le_refl _)
      exact ⟨(clippedThreshold v j (l j)).mpr (h j hj), by omega, cap.1⟩
    refine ⟨clipped v,bounds,?_⟩
    intro j hj
    have a := bounds j (by omega)
    have b := inc j hj
    rw [clipped]
    omega

/-- For demands j-u(j) with increasing left entries, all earlier
ceiling tests follow from the diagonal ones. -/
theorem suffixDiagonal (u v : Nat → Nat) (m : Nat)
    (left : ∀ i, i < m → u i ≤ u (i+1))
    (right : ∀ i, i < m → v i ≤ v (i+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j) :
    (∃ y : Nat → Nat, (∀ j, j ≤ m → j-u j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2) ∧
      (∀ j, j < m → y j ≤ y (j+1) ∧ y (j+1) ≤ y j+1)) ↔
    ∀ j, j ≤ m → j ≤ u j + v j := by
  constructor
  · rintro ⟨y,h,_⟩ j hj
    have a := h j hj
    omega
  · intro h
    have b := clippedSequence u v m left right sorted h
    refine ⟨clipped v, ?_, ?_⟩
    · intro j hj
      have a := b j hj
      omega
    · intro j hj
      have a := b (j+1) hj
      exact a.2.2.2

def leastFloor (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => max (leastFloor u j) (j+1-u (j+1))

theorem leastFloorSpec (u : Nat → Nat) (m t : Nat) :
    leastFloor u m ≤ t ↔ ∀ i, i ≤ m → i ≤ u i+t := by
  induction m with
  | zero =>
    simp only [leastFloor]
    exact ⟨fun _ i h => by omega, fun _ => Nat.zero_le _⟩
  | succ j ih =>
    rw [leastFloor]
    constructor
    · intro h i hi
      by_cases small : i ≤ j
      · exact ih.mp (by omega) i small
      have eq : i = j+1 := by omega
      subst i
      omega
    · intro h
      have last := h (j+1) (Nat.le_refl _)
      have prev := ih.mpr (fun i hi => h i (by omega))
      omega

theorem leastFloorStep (u : Nat → Nat) (j : Nat) (inc : u j ≤ u (j+1)) :
    leastFloor u j ≤ leastFloor u (j+1) ∧
    leastFloor u (j+1) ≤ leastFloor u j + 1 := by
  have h := (leastFloorSpec u j _).mp (Nat.le_refl _) j (Nat.le_refl _)
  rw [leastFloor]
  omega

theorem floorSandwich (u v y : Nat → Nat) (m : Nat)
    (bounds : ∀ j, j ≤ m → j-u j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2)
    (steps : ∀ j, j < m → y j ≤ y (j+1) ∧ y (j+1) ≤ y j+1) :
    ∀ j, j ≤ m → leastFloor u j ≤ y j ∧ y j ≤ clipped v j := by
  intro j hj
  refine ⟨?_, clippedGreatest v y m (fun i h => (bounds i h).2.1)
    (fun i h => (bounds i h).2.2) (fun i h => (steps i h).2) j hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have a := ih (by omega)
    have b := (steps j hj).1
    have c := (bounds _ hj).1
    rw [leastFloor]
    omega

/-- Every intermediate floor is realized by clamping a constant
between the two extremal sequences. -/
theorem floorRange (u v : Nat → Nat) (m i t : Nat) (hi : i ≤ m)
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (fails : ∀ j, j ≤ m → j ≤ u j + v j) :
    (∃ y : Nat → Nat, y i = t ∧
      (∀ j, j ≤ m → j-u j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2) ∧
      (∀ j, j < m → y j ≤ y (j+1) ∧ y (j+1) ≤ y j+1)) ↔
    leastFloor u i ≤ t ∧ t ≤ clipped v i := by
  constructor
  · rintro ⟨y,rfl,b,s⟩
    exact floorSandwich u v y m b s i hi
  · intro ht
    have c := clippedSequence u v m left right sorted fails
    obtain ⟨y,b,s⟩ := (suffixDiagonal u v m left right sorted).mpr fails
    refine ⟨fun j => max (leastFloor u j) (min t (clipped v j)), ?_, ?_, ?_⟩
    · dsimp; omega
    · intro j hj
      have a := floorSandwich u v y m b s j hj
      have d := c j hj
      have e := (leastFloorSpec u j _).mp (Nat.le_refl _) j (Nat.le_refl _)
      dsimp
      omega
    · intro j hj
      have a := leastFloorStep u j (left j hj)
      have d : clipped v j ≤ clipped v (j+1) ∧ clipped v (j+1) ≤ clipped v j+1 :=
        (c (j+1) hj).2.2.2
      dsimp
      omega

/-- Two individually feasible floors can be imposed together exactly
when their difference respects the unit-step constraint. -/
theorem floorPair (u v : Nat → Nat) (m i k a b : Nat) (ik : i ≤ k) (km : k ≤ m)
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (fails : ∀ j, j ≤ m → j ≤ u j + v j)
    (first : leastFloor u i ≤ a ∧ a ≤ clipped v i)
    (last : leastFloor u k ≤ b ∧ b ≤ clipped v k) :
    (∃ y : Nat → Nat, y i = a ∧ y k = b ∧
      (∀ j, j ≤ m → j-u j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2) ∧
      (∀ j, j < m → y j ≤ y (j+1) ∧ y (j+1) ≤ y j+1)) ↔
    a ≤ b ∧ b+i ≤ a+k := by
  constructor
  · rintro ⟨y,rfl,rfl,_,s⟩
    have h : ∀ j, i ≤ j → j ≤ m → y i ≤ y j ∧ y j+i ≤ y i+j := by
      intro j
      induction j with
      | zero =>
        intro l _
        have e : i = 0 := by omega
        rw [e]
        omega
      | succ j ih =>
        intro l r
        by_cases e : i = j+1
        · rw [e]; omega
        have p := ih (by omega) (by omega)
        have q := s j r
        omega
    exact h k ik km
  · rintro ⟨ab,dist⟩
    have c := clippedSequence u v m left right sorted fails
    obtain ⟨y,bounds,steps⟩ := (suffixDiagonal u v m left right sorted).mpr fails
    let z := fun j => min b (a+(j-i))
    refine ⟨fun j => max (leastFloor u j) (min (z j) (clipped v j)), ?_, ?_, ?_, ?_⟩
    · dsimp [z]; omega
    · dsimp [z]; omega
    · intro j hj
      have p := floorSandwich u v y m bounds steps j hj
      have q := c j hj
      have e := (leastFloorSpec u j _).mp (Nat.le_refl _) j (Nat.le_refl _)
      dsimp
      omega
    · intro j hj
      have p := leastFloorStep u j (left j hj)
      have q : clipped v j ≤ clipped v (j+1) ∧ clipped v (j+1) ≤ clipped v j+1 :=
        (c (j+1) hj).2.2.2
      dsimp [z]
      omega

/-- Interpolate any finite list of compatible prescribed floors. -/
theorem floorMany (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (fails : ∀ j, j ≤ m → j ≤ u j + v j)
    (valid : ∀ p ∈ ps, p.1 ≤ m ∧ leastFloor u p.1 ≤ p.2 ∧ p.2 ≤ clipped v p.1)
    (compat : ∀ p ∈ ps, ∀ q ∈ ps, p.2 ≤ q.2 + (p.1-q.1)) :
    ∃ y : Nat → Nat, (∀ p ∈ ps, y p.1 = p.2) ∧
      (∀ j, j ≤ m → j-u j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2) ∧
      (∀ j, j < m → y j ≤ y (j+1) ∧ y (j+1) ≤ y j+1) := by
  induction ps with
  | nil =>
    obtain ⟨y,b,s⟩ := (suffixDiagonal u v m left right sorted).mpr fails
    exact ⟨y,by simp,b,s⟩
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at valid compat
    obtain ⟨y,h,b,s⟩ := ih valid.2 (fun q hq => (compat.2 q hq).2)
    let z := fun j => max (p.2-(p.1-j)) (min (y j) (p.2+(j-p.1)))
    have c := clippedSequence u v m left right sorted fails
    let w := fun j => max (leastFloor u j) (min (z j) (clipped v j))
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [List.forall_mem_cons]
      constructor
      · dsimp [w,z]; omega
      · intro q hq
        have a := compat.1.2 q hq
        have d := (compat.2 q hq).1
        have e := valid.2 q hq
        dsimp [w,z]
        rw [h q hq]
        omega
    · intro j hj
      have a := floorSandwich u v y m b s j hj
      have d := c j hj
      have e := (leastFloorSpec u j _).mp (Nat.le_refl _) j (Nat.le_refl _)
      dsimp [w]
      omega
    · intro j hj
      have a := leastFloorStep u j (left j hj)
      have d : clipped v j ≤ clipped v (j+1) ∧ clipped v (j+1) ≤ clipped v j+1 :=
        (c (j+1) hj).2.2.2
      have e := s j hj
      have f : z j ≤ z (j+1) ∧ z (j+1) ≤ z j+1 := by dsimp [z]; omega
      dsimp [w]
      omega

/-- Exact feasibility of any finite list of prescribed suffix floors. -/
theorem floorManyIff (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ ps, p.1 ≤ m) :
    (∃ y : Nat → Nat, (∀ p ∈ ps, y p.1 = p.2) ∧
      (∀ j, j ≤ m → j-u j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2) ∧
      (∀ j, j < m → y j ≤ y (j+1) ∧ y (j+1) ≤ y j+1)) ↔
    (∀ j, j ≤ m → j ≤ u j + v j) ∧
    (∀ p ∈ ps, leastFloor u p.1 ≤ p.2 ∧ p.2 ≤ clipped v p.1) ∧
    (∀ p ∈ ps, ∀ q ∈ ps, p.2 ≤ q.2 + (p.1-q.1)) := by
  constructor
  · rintro ⟨y,eq,b,s⟩
    have span : ∀ i j, i ≤ j → j ≤ m → y i ≤ y j ∧ y j ≤ y i+(j-i) := by
      intro i j
      induction j with
      | zero =>
        intro h _
        have e : i = 0 := by omega
        subst i
        omega
      | succ j ih =>
        intro h k
        by_cases e : i = j+1
        · subst i; omega
        have a := ih (by omega) (by omega)
        have d := s j k
        omega
    refine ⟨?_,?_,?_⟩
    · intro j hj
      have h := b j hj
      omega
    · intro p hp
      have h := floorSandwich u v y m b s _ (inside p hp)
      rw [eq p hp] at h
      exact h
    · intro p hp q hq
      have a := eq p hp
      have d := eq q hq
      by_cases h : p.1 ≤ q.1
      · have c := span _ _ h (inside q hq)
        omega
      · have c := span q.1 p.1 (by omega) (inside p hp)
        omega
  · rintro ⟨fails,valid,compat⟩
    exact floorMany u v m ps left right sorted fails
      (fun p hp => ⟨inside p hp,valid p hp⟩) compat

def realizable (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat)) :=
  ∃ y : Nat → Nat, (∀ p ∈ ps, y p.1 = p.2) ∧
    (∀ j, j ≤ m → j-u j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2) ∧
    (∀ j, j < m → y j ≤ y (j+1) ∧ y (j+1) ≤ y j+1)

/-- A failed prescription has a witness of size at most two. -/
theorem floorHelly (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ ps, p.1 ≤ m) :
    realizable u v m ps ↔ realizable u v m [] ∧
      ∀ p ∈ ps, ∀ q ∈ ps, realizable u v m [p,q] := by
  constructor
  · rintro ⟨y,h,b,s⟩
    refine ⟨⟨y,by simp,b,s⟩,?_⟩
    intro p hp q hq
    exact ⟨y,by simp [h p hp,h q hq],b,s⟩
  · rintro ⟨base,pairs⟩
    have localPair := fun p hp q hq =>
      (floorManyIff u v m [p,q] left right sorted
        (by simp [inside p hp,inside q hq])).mp (pairs p hp q hq)
    apply (floorManyIff u v m ps left right sorted inside).mpr
    refine ⟨((floorManyIff u v m [] left right sorted (by simp)).mp base).1,?_,?_⟩
    · intro p hp
      exact (localPair p hp p hp).2.1 p (by simp)
    · intro p hp q hq
      exact (localPair p hp q hq).2.2 p (by simp) q (by simp)

/-- Test a new prescribed floor against an already feasible list in one pass. -/
theorem extendFloors (u v : Nat → Nat) (m i t : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (hi : i ≤ m)
    (base : realizable u v m ps) :
    realizable u v m ((i,t)::ps) ↔
      leastFloor u i ≤ t ∧ t ≤ clipped v i ∧
      ∀ p ∈ ps, p.2 ≤ t+(p.1-i) ∧ t ≤ p.2+(i-p.1) := by
  obtain ⟨fails,bounds,pairs⟩ := (floorManyIff u v m ps left right sorted inside).mp base
  have dom : ∀ p ∈ (i,t)::ps, p.1 ≤ m := by
    simp only [List.forall_mem_cons]
    exact ⟨hi,inside⟩
  unfold realizable
  rw [floorManyIff u v m _ left right sorted dom]
  simp only [List.forall_mem_cons]
  constructor
  · rintro ⟨_,⟨⟨a,b⟩,_⟩,⟨⟨_,f⟩,g⟩⟩
    exact ⟨a,b,fun p hp => ⟨(g p hp).1,f p hp⟩⟩
  · rintro ⟨a,b,h⟩
    exact ⟨fails,⟨⟨a,b⟩,bounds⟩,⟨⟨by omega,fun p hp => (h p hp).2⟩,
      fun p hp => ⟨(h p hp).1,pairs p hp⟩⟩⟩

/-- Even with arbitrary other floors fixed, the remaining choices
at a single position form an integer interval. -/
theorem conditionalInterval (u v : Nat → Nat) (m i a t b : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (hi : i ≤ m)
    (low : realizable u v m ((i,a)::ps)) (high : realizable u v m ((i,b)::ps))
    (lower : a ≤ t) (tb : t ≤ b) : realizable u v m ((i,t)::ps) := by
  have base : realizable u v m ps := by
    obtain ⟨y,h,s,d⟩ := low
    exact ⟨y,fun p hp => h p (List.mem_cons_of_mem _ hp),s,d⟩
  have test := fun z => extendFloors u v m i z ps left right sorted inside hi base
  obtain ⟨l,_,f⟩ := (test a).mp low
  obtain ⟨_,r,g⟩ := (test b).mp high
  apply (test t).mpr
  refine ⟨by omega,by omega,?_⟩
  intro p hp
  have x := f p hp
  have y := g p hp
  omega

/-- Intersect the unrestricted floor interval with each prescription. -/
def floorWindow (i l h : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (l,h)
  | (j,a)::ps => floorWindow i (max l (a-(j-i))) (min h (a+(i-j))) ps

theorem floorWindowSpec (i l h t : Nat) (ps : List (Nat × Nat)) :
    ((floorWindow i l h ps).1 ≤ t ∧ t ≤ (floorWindow i l h ps).2) ↔
    l ≤ t ∧ t ≤ h ∧ ∀ p ∈ ps, p.2 ≤ t+(p.1-i) ∧ t ≤ p.2+(i-p.1) := by
  induction ps generalizing l h with
  | nil => simp [floorWindow]
  | cons p ps ih =>
    obtain ⟨j,a⟩ := p
    rw [floorWindow, ih]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨x,y,z⟩
      exact ⟨by omega,by omega,⟨by omega,by omega⟩,z⟩
    · rintro ⟨x,y,⟨a1,a2⟩,z⟩
      exact ⟨by omega,by omega,z⟩

theorem floorWindowExact (u v : Nat → Nat) (m i t : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (hi : i ≤ m)
    (base : realizable u v m ps) :
    let w := floorWindow i (leastFloor u i) (clipped v i) ps
    realizable u v m ((i,t)::ps) ↔ w.1 ≤ t ∧ t ≤ w.2 := by
  dsimp only
  rw [floorWindowSpec, extendFloors u v m i t ps left right sorted inside hi base]

/-- Both computed bounds can be prescribed, even after fixing other positions. -/
theorem windowEndpoints (u v : Nat → Nat) (m i : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (hi : i ≤ m)
    (base : realizable u v m ps) :
    let w := floorWindow i (leastFloor u i) (clipped v i) ps
    w.1 ≤ w.2 ∧ realizable u v m ((i,w.1)::ps) ∧ realizable u v m ((i,w.2)::ps) := by
  intro w
  have test : ∀ t, realizable u v m ((i,t)::ps) ↔ w.1 ≤ t ∧ t ≤ w.2 :=
    fun t => floorWindowExact u v m i t ps left right sorted inside hi base
  obtain ⟨y,h,b,s⟩ := base
  have r : realizable u v m ((i,y i)::ps) := by
    refine ⟨y,?_,b,s⟩
    simp only [List.forall_mem_cons]
    exact ⟨trivial,h⟩
  have a := (test _).mp r
  have le := Nat.le_trans a.1 a.2
  exact ⟨le,(test _).mpr ⟨Nat.le_refl _,le⟩,(test _).mpr ⟨le,Nat.le_refl _⟩⟩

/-- A prescribed value is forced precisely when the computed window collapses. -/
theorem forcedFloor (u v : Nat → Nat) (m i t : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (hi : i ≤ m)
    (base : realizable u v m ps) :
    (∀ x, realizable u v m ((i,x)::ps) → x = t) ↔
      floorWindow i (leastFloor u i) (clipped v i) ps = (t,t) := by
  constructor
  · intro h
    obtain ⟨_,lo,up⟩ := windowEndpoints u v m i ps left right sorted inside hi base
    exact Prod.ext (h _ lo) (h _ up)
  · intro eq x hx
    have a := (floorWindowExact u v m i x ps left right sorted inside hi base).mp hx
    rw [eq] at a
    exact Nat.le_antisymm a.2 a.1

/-- Adding feasible prescriptions can only narrow a conditional window. -/
theorem windowSubset (u v : Nat → Nat) (m i : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ qs, p.1 ≤ m) (hi : i ≤ m)
    (sub : ∀ p ∈ ps, p ∈ qs) (base : realizable u v m qs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    (w ps).1 ≤ (w qs).1 ∧ (w qs).2 ≤ (w ps).2 := by
  intro w
  obtain ⟨_,lo,up⟩ := windowEndpoints u v m i qs left right sorted inside hi base
  have restrict : ∀ t, realizable u v m ((i,t)::qs) →
      (w ps).1 ≤ t ∧ t ≤ (w ps).2 := by
    intro t r
    have a := (floorWindowExact u v m i t qs left right sorted inside hi base).mp r
    obtain ⟨l,h,f⟩ := (floorWindowSpec _ _ _ _ qs).mp a
    exact (floorWindowSpec _ _ _ _ ps).mpr ⟨l,h,fun p hp => f p (sub p hp)⟩
  exact ⟨(restrict _ lo).1,(restrict _ up).2⟩

/-- The two endpoint profiles themselves satisfy every prescription and
every step constraint. Each coordinate extremum thus holds simultaneously. -/
theorem windowProfiles (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (base : realizable u v m ps) :
    let w := fun i => floorWindow i (leastFloor u i) (clipped v i) ps
    ∀ y ∈ [fun i => (w i).1, fun i => (w i).2],
      (∀ p ∈ ps, y p.1 = p.2) ∧
      (∀ j, j ≤ m → j-u j ≤ y j ∧ y j ≤ v j ∧ y j ≤ j/2) ∧
      (∀ j, j < m → y j ≤ y (j+1) ∧ y (j+1) ≤ y j+1) := by
  intro w
  have ends := fun i hi => windowEndpoints u v m i ps left right sorted inside hi base
  have range : ∀ i j t, i ≤ m → j ≤ m → realizable u v m ((i,t)::ps) →
      ∃ x, (w j).1 ≤ x ∧ x ≤ (w j).2 ∧
        (i+1 = j → t ≤ x ∧ x ≤ t+1) ∧ (j+1 = i → x ≤ t ∧ t ≤ x+1) := by
    rintro i j t hi hj ⟨z,h,b,s⟩
    rw [List.forall_mem_cons] at h
    have r : realizable u v m ((j,z j)::ps) :=
      ⟨z, List.forall_mem_cons.mpr ⟨rfl,h.2⟩,b,s⟩
    obtain ⟨l,a⟩ := (floorWindowExact u v m j _ ps left right sorted inside hj base).mp r
    have e : z i = t := h.1
    refine ⟨z j,l,a,?_,?_⟩
    · rintro rfl
      rw [← e]
      exact s i hj
    · rintro rfl
      rw [← e]
      exact s j hi
  intro y hy
  have att : ∀ i, i ≤ m → realizable u v m ((i,y i)::ps) := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact (ends i hi).2.1
    · exact (ends i hi).2.2
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨z,h,_⟩ := att _ (inside p hp)
    rw [List.forall_mem_cons] at h
    exact Eq.trans (Eq.symm h.1) (h.2 p hp)
  · intro j hj
    obtain ⟨z,h,b,_⟩ := att j hj
    have e : z j = y j := h _ (.head _)
    rw [← e]
    exact b j hj
  · intro j hj
    have le := Nat.le_of_lt hj
    obtain ⟨x,l,a,f,_⟩ := range j (j+1) _ le hj (att j le)
    obtain ⟨z,b,c,_,g⟩ := range (j+1) j _ hj le (att (j+1) hj)
    have hx := f rfl
    have hz := g rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl <;> dsimp only at hx hz ⊢ <;> omega

/-- Every pair of feasible values at every position agrees exactly when
all conditional windows have width zero. -/
theorem uniqueProfile (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (left : ∀ j, j < m → u j ≤ u (j+1))
    (right : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (base : realizable u v m ps) :
    let w := fun i => floorWindow i (leastFloor u i) (clipped v i) ps
    (∀ i, i ≤ m → ∀ a b, realizable u v m ((i,a)::ps) →
      realizable u v m ((i,b)::ps) → a = b) ↔
      ∀ i, i ≤ m → (w i).1 = (w i).2 := by
  intro w
  constructor
  · intro h i hi
    obtain ⟨_,l,r⟩ := windowEndpoints u v m i ps left right sorted inside hi base
    exact h i hi _ _ l r
  · intro h i hi a b ha hb
    have eq : w i = ((w i).1,(w i).1) := Prod.ext rfl (h i hi).symm
    have fixed := (forcedFloor u v m i (w i).1 ps left right sorted inside hi base).mpr eq
    exact (fixed a ha).trans (fixed b hb).symm

/-- Updating the window by one prescription costs two scalar comparisons
once the original bounds are known. -/
theorem windowUpdate (i l h j a : Nat) (ps : List (Nat × Nat)) :
    let w := floorWindow i l h ps
    floorWindow i l h ((j,a)::ps) =
      (max w.1 (a-(j-i)), min w.2 (a+(i-j))) := by
  induction ps generalizing l h with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,b⟩ := p
    dsimp only [floorWindow]
    have e := ih (max l (b-(k-i))) (min h (b+(i-k)))
    dsimp only [floorWindow] at e
    rw [← e]
    congr 1 <;> omega

/-- Independently computed prescription windows combine by intersection,
including when the intersection is empty. -/
theorem windowMerge (i l h : Nat) (ps qs : List (Nat × Nat)) :
    let w := floorWindow i l h
    w (ps ++ qs) = (max (w ps).1 (w qs).1, min (w ps).2 (w qs).2) := by
  dsimp only
  induction ps with
  | nil =>
    simp only [List.nil_append, floorWindow]
    induction qs with
    | nil => simp [floorWindow]
    | cons p qs ih =>
      obtain ⟨j,a⟩ := p
      rw [windowUpdate]
      have h₁ := congrArg Prod.fst ih
      have h₂ := congrArg Prod.snd ih
      dsimp only at h₁ h₂
      apply Prod.ext <;> dsimp only <;> omega
  | cons p ps ih =>
    obtain ⟨j,a⟩ := p
    rw [List.cons_append, windowUpdate, windowUpdate, ih]
    apply Prod.ext <;> dsimp only <;> omega

/-- With a feasible background, two individually feasible prescriptions
can be imposed together exactly when their mutual slope is admissible. -/
theorem conditionalPair (u v : Nat → Nat) (m i j a b : Nat) (ps : List (Nat × Nat))
    (left : ∀ k, k < m → u k ≤ u (k+1))
    (right : ∀ k, k < m → v k ≤ v (k+1))
    (sorted : ∀ k, k ≤ m → v k ≤ u k)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (hi : i ≤ m) (hj : j ≤ m)
    (ha : realizable u v m ((i,a)::ps)) (hb : realizable u v m ((j,b)::ps)) :
    realizable u v m ((i,a)::(j,b)::ps) ↔ b ≤ a+(j-i) ∧ a ≤ b+(i-j) := by
  have base : realizable u v m ps := by
    obtain ⟨z,h,r⟩ := ha
    exact ⟨z,fun p hp => h p (.tail _ hp),r⟩
  have dom : ∀ p ∈ (j,b)::ps, p.1 ≤ m := List.forall_mem_cons.mpr ⟨hj,inside⟩
  obtain ⟨l,r,rest⟩ := (extendFloors u v m i a ps left right sorted inside hi base).mp ha
  rw [extendFloors u v m i a _ left right sorted dom hi hb, List.forall_mem_cons]
  exact ⟨fun h => h.2.2.1,fun h => ⟨l,r,h,rest⟩⟩

/-- Two feasible lists can be joined exactly when every cross pair
obeys the slope bounds. Internal pairs need no further checks. -/
theorem joinPrescriptions (u v : Nat → Nat) (m : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ k, k < m → u k ≤ u (k+1))
    (right : ∀ k, k < m → v k ≤ v (k+1))
    (sorted : ∀ k, k ≤ m → v k ≤ u k)
    (inside : ∀ p ∈ ps ++ qs, p.1 ≤ m)
    (hp : realizable u v m ps) (hq : realizable u v m qs) :
    realizable u v m (ps ++ qs) ↔
      ∀ p ∈ ps, ∀ q ∈ qs, p.2 ≤ q.2 + (p.1-q.1) ∧ q.2 ≤ p.2 + (q.1-p.1) := by
  have l : ∀ p ∈ ps, p ∈ ps ++ qs := fun _ h => List.mem_append.mpr (.inl h)
  have r : ∀ p ∈ qs, p ∈ ps ++ qs := fun _ h => List.mem_append.mpr (.inr h)
  obtain ⟨d,b,c⟩ := (floorManyIff u v m ps left right sorted
    (fun p h => inside p (l p h))).mp hp
  obtain ⟨_,e,f⟩ := (floorManyIff u v m qs left right sorted
    (fun p h => inside p (r p h))).mp hq
  unfold realizable
  rw [floorManyIff u v m _ left right sorted inside]
  constructor
  · rintro ⟨_,_,g⟩ p a q z
    exact ⟨g p (l p a) q (r q z),g q (r q z) p (l p a)⟩
  · intro g
    refine ⟨d,fun p h => (List.mem_append.mp h).elim (b p) (e p),?_⟩
    intro p a q z
    rcases List.mem_append.mp a with i | i <;> rcases List.mem_append.mp z with j | j
    · exact c p i q j
    · exact (g p i q j).1
    · exact (g q j p i).2
    · exact f p i q j

/-- For separated feasible blocks a single boundary comparison replaces
all cross comparisons. -/
theorem joinOrderedBlocks (u v : Nat → Nat) (m : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ k, k < m → u k ≤ u (k+1))
    (right : ∀ k, k < m → v k ≤ v (k+1))
    (sorted : ∀ k, k ≤ m → v k ≤ u k)
    (inside : ∀ p ∈ ps ++ qs, p.1 ≤ m)
    (hp : realizable u v m ps) (hq : realizable u v m qs)
    {a b : Nat × Nat} (ha : a ∈ ps) (hb : b ∈ qs)
    (last : ∀ p ∈ ps, p.1 ≤ a.1) (first : ∀ q ∈ qs, b.1 ≤ q.1)
    (sep : a.1 ≤ b.1) :
    realizable u v m (ps ++ qs) ↔ a.2 ≤ b.2 ∧ b.2 ≤ a.2 + (b.1-a.1) := by
  rw [joinPrescriptions u v m ps qs left right sorted inside hp hq]
  constructor
  · intro cross
    have h := cross a ha b hb
    omega
  · intro bridge p i q j
    have l := ((floorManyIff u v m ps left right sorted
      (fun z hz => inside z (List.mem_append.mpr (.inl hz)))).mp hp).2.2
    have r := ((floorManyIff u v m qs left right sorted
      (fun z hz => inside z (List.mem_append.mpr (.inr hz)))).mp hq).2.2
    have pa := l p i a ha
    have ap := l a ha p i
    have bq := r b hb q j
    have qb := r q j b hb
    have le := last p i
    have ge := first q j
    omega

/-- For a new rightmost prescription only the previous rightmost
value and the unconditional bounds matter. -/
theorem appendRight (u v : Nat → Nat) (m i t : Nat) (ps : List (Nat × Nat))
    (left : ∀ k, k < m → u k ≤ u (k+1))
    (right : ∀ k, k < m → v k ≤ v (k+1))
    (sorted : ∀ k, k ≤ m → v k ≤ u k)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (hi : i ≤ m)
    (hp : realizable u v m ps) {a : Nat × Nat} (ha : a ∈ ps)
    (last : ∀ p ∈ ps, p.1 ≤ a.1) (sep : a.1 ≤ i) :
    realizable u v m ((i,t)::ps) ↔
      leastFloor u i ≤ t ∧ t ≤ clipped v i ∧ a.2 ≤ t ∧ t ≤ a.2+(i-a.1) := by
  rw [extendFloors u v m i t ps left right sorted inside hi hp]
  constructor
  · rintro ⟨l,h,g⟩
    have e := g a ha
    omega
  · rintro ⟨l,h,lo,up⟩
    refine ⟨l,h,?_⟩
    intro p j
    have rel := ((floorManyIff u v m ps left right sorted inside).mp hp).2.2
    have pa := rel p j a ha
    have ap := rel a ha p j
    have le := last p j
    omega

/-- Beyond the last prescription the entire feasible history can be
replaced by that one entry, without changing any future one-point test. -/
theorem rightMemory (u v : Nat → Nat) (m i t : Nat) (ps : List (Nat × Nat))
    (left : ∀ k, k < m → u k ≤ u (k+1))
    (right : ∀ k, k < m → v k ≤ v (k+1))
    (sorted : ∀ k, k ≤ m → v k ≤ u k)
    (inside : ∀ p ∈ ps, p.1 ≤ m) (hi : i ≤ m)
    (hp : realizable u v m ps) {a : Nat × Nat} (ha : a ∈ ps)
    (last : ∀ p ∈ ps, p.1 ≤ a.1) (sep : a.1 ≤ i) :
    realizable u v m ((i,t)::ps) ↔ realizable u v m [(i,t),a] := by
  have single : realizable u v m [a] := by
    obtain ⟨z,h,b⟩ := hp
    exact ⟨z,by simpa using h a ha,b⟩
  have dom : ∀ p ∈ [a], p.1 ≤ m := by simpa using inside a ha
  exact (appendRight u v m i t ps left right sorted inside hi hp ha last sep).trans
    (appendRight u v m i t [a] left right sorted dom hi single
      (List.mem_singleton_self a) (by simp) sep).symm

/-- The rightmost prescription suffices for an arbitrary future block,
even if that block is internally inconsistent or presented out of order. -/
theorem futureMemory (u v : Nat → Nat) (m : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ k, k < m → u k ≤ u (k+1))
    (right : ∀ k, k < m → v k ≤ v (k+1))
    (sorted : ∀ k, k ≤ m → v k ≤ u k)
    (inside : ∀ p ∈ ps ++ qs, p.1 ≤ m)
    (hp : realizable u v m ps) {a : Nat × Nat} (ha : a ∈ ps)
    (last : ∀ p ∈ ps, p.1 ≤ a.1) (future : ∀ q ∈ qs, a.1 ≤ q.1) :
    realizable u v m (ps ++ qs) ↔ realizable u v m (a::qs) := by
  constructor
  · rintro ⟨z,h,b⟩
    refine ⟨z,List.forall_mem_cons.mpr ⟨h a (List.mem_append.mpr (.inl ha)),?_⟩,b⟩
    exact fun q j => h q (List.mem_append.mpr (.inr j))
  · rintro ⟨z,h,b⟩
    have hq : realizable u v m qs := ⟨z,fun q j => h q (.tail _ j),b⟩
    apply (joinPrescriptions u v m ps qs left right sorted inside hp hq).mpr
    intro p i q j
    have dom : ∀ r ∈ ps, r.1 ≤ m :=
      fun r hr => inside r (List.mem_append.mpr (.inl hr))
    have qm := inside q (List.mem_append.mpr (.inr j))
    have pair : realizable u v m [(q.1,q.2),a] := by
      refine ⟨z,?_,b⟩
      simp only [List.forall_mem_cons]
      exact ⟨h q (.tail _ j),h a (.head _),by simp⟩
    have ext := (rightMemory u v m q.1 q.2 ps left right sorted dom qm hp ha last
      (future q j)).mpr pair
    exact ((extendFloors u v m q.1 q.2 ps left right sorted dom qm hp).mp ext).2.2 p i

/-- Conditional feasibility factors at any prescribed cut, without
monotonicity assumptions on the two envelopes. -/
theorem spliceCut (u v : Nat → Nat) (m i t : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, i ≤ q.1) :
    realizable u v m ((i,t)::(ps ++ qs)) ↔
      realizable u v m ((i,t)::ps) ∧ realizable u v m ((i,t)::qs) := by
  constructor
  · rintro ⟨z,h,b⟩
    simp only [List.forall_mem_cons,List.mem_append] at h
    exact ⟨⟨z,List.forall_mem_cons.mpr ⟨h.1,fun p hp => h.2 p (.inl hp)⟩,b⟩,
      ⟨z,List.forall_mem_cons.mpr ⟨h.1,fun q hq => h.2 q (.inr hq)⟩,b⟩⟩
  · rintro ⟨⟨x,hx,bx,sx⟩,⟨y,hy,byy,sy⟩⟩
    simp only [List.forall_mem_cons] at hx hy
    have e : x i = y i := hx.1.trans hy.1.symm
    refine ⟨fun j => if j ≤ i then x j else y j,?_,?_,?_⟩
    · rw [List.forall_mem_cons]
      refine ⟨by simpa using hx.1,?_⟩
      intro p hp
      rcases List.mem_append.mp hp with l | r
      · simpa [left p l] using hx.2 p l
      · have ge := right p r
        dsimp only
        split
        · have eq : p.1 = i := by omega
          rw [eq,e,← eq]
          exact hy.2 p r
        · exact hy.2 p r
    · intro j hj
      dsimp only
      split
      · exact bx j hj
      · exact byy j hj
    · intro j hj
      have a := sx j hj
      have b := sy j hj
      by_cases eq : j = i
      · subst j
        simpa [e,show ¬i+1 ≤ i by omega] using b
      · by_cases lt : j < i
        · simpa [show j ≤ i by omega,show j+1 ≤ i by omega] using a
        · simpa [show ¬j ≤ i by omega,show ¬j+1 ≤ i by omega] using b

/-- Two separated lists admit a common realization iff their attainable
values at a separating index intersect. -/
theorem cutIntersection (u v : Nat → Nat) (m i : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, i ≤ q.1) :
    realizable u v m (ps ++ qs) ↔
      ∃ t, realizable u v m ((i,t)::ps) ∧ realizable u v m ((i,t)::qs) := by
  constructor
  · rintro ⟨z,h,b⟩
    exact ⟨z i,(spliceCut u v m i _ ps qs left right).mp
      ⟨z,List.forall_mem_cons.mpr ⟨rfl,h⟩,b⟩⟩
  · rintro ⟨t,h⟩
    obtain ⟨z,r,b⟩ := (spliceCut u v m i t ps qs left right).mpr h
    exact ⟨z,fun p hp => r p (.tail _ hp),b⟩

/-- A constant-time compatibility test given the two cut windows. -/
theorem cutWindowTest (u v : Nat → Nat) (m i : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, i ≤ q.1)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ q ∈ qs, q.1 ≤ m) (hi : i ≤ m)
    (hp : realizable u v m ps) (hq : realizable u v m qs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    realizable u v m (ps ++ qs) ↔
      max (w ps).1 (w qs).1 ≤ min (w ps).2 (w qs).2 := by
  intro w
  have dom := fun p h => Nat.le_trans (left p h) hi
  have l : ∀ t, realizable u v m ((i,t)::ps) ↔ (w ps).1 ≤ t ∧ t ≤ (w ps).2 :=
    fun t => floorWindowExact u v m i t ps inc rise sorted dom hi hp
  have r : ∀ t, realizable u v m ((i,t)::qs) ↔ (w qs).1 ≤ t ∧ t ≤ (w qs).2 :=
    fun t => floorWindowExact u v m i t qs inc rise sorted inside hi hq
  rw [cutIntersection u v m i ps qs left right]
  simp only [l,r]
  constructor
  · rintro ⟨t,a,b⟩
    omega
  · intro h
    exact ⟨max (w ps).1 (w qs).1,by omega⟩

/-- Incompatible feasible blocks have a strict separating threshold
at the cut. The two directions correspond to the two possible orders. -/
theorem cutSeparation (u v : Nat → Nat) (m i : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, i ≤ q.1)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ q ∈ qs, q.1 ≤ m) (hi : i ≤ m)
    (hp : realizable u v m ps) (hq : realizable u v m qs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    ¬ realizable u v m (ps ++ qs) ↔
      (w ps).2 < (w qs).1 ∨ (w qs).2 < (w ps).1 := by
  intro w
  have dom := fun p h => Nat.le_trans (left p h) hi
  have a : (w ps).1 ≤ (w ps).2 :=
    (windowEndpoints u v m i ps inc rise sorted dom hi hp).1
  have b : (w qs).1 ≤ (w qs).2 :=
    (windowEndpoints u v m i qs inc rise sorted inside hi hq).1
  have test : realizable u v m (ps ++ qs) ↔
      max (w ps).1 (w qs).1 ≤ min (w ps).2 (w qs).2 :=
    cutWindowTest u v m i ps qs left right inc rise sorted inside hi hp hq
  rw [test]
  omega

/-- With separated blocks the attainable cut values are exactly the
intersection of the individual windows, even before joint feasibility
has been established. -/
theorem cutValues (u v : Nat → Nat) (m i t : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, i ≤ q.1)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ q ∈ qs, q.1 ≤ m) (hi : i ≤ m)
    (hp : realizable u v m ps) (hq : realizable u v m qs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    realizable u v m ((i,t)::(ps ++ qs)) ↔
      max (w ps).1 (w qs).1 ≤ t ∧ t ≤ min (w ps).2 (w qs).2 := by
  dsimp only
  have dom := fun p h => Nat.le_trans (left p h) hi
  have l := floorWindowExact u v m i t ps inc rise sorted dom hi hp
  have r := floorWindowExact u v m i t qs inc rise sorted inside hi hq
  dsimp only at l r
  rw [spliceCut u v m i t ps qs left right,l,r]
  omega

/-- A cut is feasible and forced exactly when the two windows
intersect in a singleton. No joint feasibility assumption is needed. -/
theorem uniqueCut (u v : Nat → Nat) (m i t : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, i ≤ q.1)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ q ∈ qs, q.1 ≤ m) (hi : i ≤ m)
    (hp : realizable u v m ps) (hq : realizable u v m qs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    (∀ s, realizable u v m ((i,s)::(ps ++ qs)) ↔ s = t) ↔
      max (w ps).1 (w qs).1 = t ∧ min (w ps).2 (w qs).2 = t := by
  intro w
  let l := max (w ps).1 (w qs).1
  let r := min (w ps).2 (w qs).2
  have test : ∀ s, realizable u v m ((i,s)::(ps ++ qs)) ↔ l ≤ s ∧ s ≤ r :=
    fun s => cutValues u v m i s ps qs left right inc rise sorted inside hi hp hq
  change _ ↔ l = t ∧ r = t
  simp only [test]
  constructor
  · intro h
    have ok := (h t).mpr rfl
    exact ⟨(h l).mp (by omega),(h r).mp (by omega)⟩
  · intro h s
    omega

/-- Enumerate the attainable cut values without duplicates, including
the empty intersection. The list length is the truncated width r+1-l. -/
theorem cutEnumeration (u v : Nat → Nat) (m i t : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, i ≤ q.1)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ q ∈ qs, q.1 ≤ m) (hi : i ≤ m)
    (hp : realizable u v m ps) (hq : realizable u v m qs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    let l := max (w ps).1 (w qs).1
    let r := min (w ps).2 (w qs).2
    realizable u v m ((i,t)::(ps ++ qs)) ↔
      t ∈ (List.range (r+1-l)).map (fun k => l+k) := by
  intro w l r
  have h : realizable u v m ((i,t)::(ps ++ qs)) ↔ l ≤ t ∧ t ≤ r :=
    cutValues u v m i t ps qs left right inc rise sorted inside hi hp hq
  rw [h,List.mem_map]
  simp only [List.mem_range]
  constructor
  · intro bounds
    exact ⟨t-l,by omega,by omega⟩
  · rintro ⟨k,hk,e⟩
    omega

/-- Exact count with a duplicate-free witness list. -/
theorem cutCount (u v : Nat → Nat) (m i : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, i ≤ q.1)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j)
    (inside : ∀ q ∈ qs, q.1 ≤ m) (hi : i ≤ m)
    (hp : realizable u v m ps) (hq : realizable u v m qs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    let l := max (w ps).1 (w qs).1
    let r := min (w ps).2 (w qs).2
    ∃ ts : List Nat, ts.Nodup ∧ ts.length = r+1-l ∧
      ∀ t, t ∈ ts ↔ realizable u v m ((i,t)::(ps ++ qs)) := by
  intro w l r
  refine ⟨(List.range (r+1-l)).map (fun k => l+k),?_,by simp,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (Nat.add_left_cancel e)) List.nodup_range
  · intro t
    exact (cutEnumeration u v m i t ps qs left right inc rise sorted inside hi hp hq).symm

/-- With a fixed cut value, replacing the left prescriptions by another
feasible left block preserves every possible right continuation. -/
theorem cutReplacement (u v : Nat → Nat) (m i t : Nat)
    (ps rs qs : List (Nat × Nat))
    (lp : ∀ p ∈ ps, p.1 ≤ i) (lr : ∀ p ∈ rs, p.1 ≤ i)
    (right : ∀ q ∈ qs, i ≤ q.1)
    (hp : realizable u v m ((i,t)::ps)) (hr : realizable u v m ((i,t)::rs)) :
    realizable u v m ((i,t)::(ps ++ qs)) ↔
      realizable u v m ((i,t)::(rs ++ qs)) := by
  rw [spliceCut u v m i t ps qs lp right,spliceCut u v m i t rs qs lr right]
  exact ⟨fun h => ⟨hr,h.2⟩,fun h => ⟨hp,h.2⟩⟩

/-- Two left blocks have identical behavior on every continuation iff
they admit exactly the same cut values. -/
theorem continuationIff (u v : Nat → Nat) (m i : Nat) (ps rs : List (Nat × Nat))
    (lp : ∀ p ∈ ps, p.1 ≤ i) (lr : ∀ p ∈ rs, p.1 ≤ i) :
    (∀ qs : List (Nat × Nat), (∀ q ∈ qs, i ≤ q.1) →
      (realizable u v m (ps ++ qs) ↔ realizable u v m (rs ++ qs))) ↔
    (∀ t, realizable u v m ((i,t)::ps) ↔ realizable u v m ((i,t)::rs)) := by
  constructor
  · intro h t
    have rotate : ∀ xs, realizable u v m (xs ++ [(i,t)]) ↔
        realizable u v m ((i,t)::xs) := by
      intro xs
      have mem : ∀ p, p ∈ xs ++ [(i,t)] ↔ p ∈ (i,t)::xs := by
        intro p
        simp [or_comm]
      unfold realizable
      constructor
      · rintro ⟨z,hz,b⟩
        exact ⟨z,fun p hp => hz p ((mem p).mpr hp),b⟩
      · rintro ⟨z,hz,b⟩
        exact ⟨z,fun p hp => hz p ((mem p).mp hp),b⟩
    exact (rotate ps).symm.trans ((h [(i,t)] (by simp)).trans (rotate rs))
  · intro h qs right
    rw [cutIntersection u v m i ps qs lp right,cutIntersection u v m i rs qs lr right]
    simp only [h]

/-- The two window endpoints completely classify feasible histories
by their admissible continuations. -/
theorem continuationWindow (u v : Nat → Nat) (m i : Nat) (ps rs : List (Nat × Nat))
    (lp : ∀ p ∈ ps, p.1 ≤ i) (lr : ∀ p ∈ rs, p.1 ≤ i)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j) (hi : i ≤ m)
    (hp : realizable u v m ps) (hr : realizable u v m rs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    (∀ qs : List (Nat × Nat), (∀ q ∈ qs, i ≤ q.1) →
      (realizable u v m (ps ++ qs) ↔ realizable u v m (rs ++ qs))) ↔ w ps = w rs := by
  intro w
  have dp := fun p h => Nat.le_trans (lp p h) hi
  have dr := fun p h => Nat.le_trans (lr p h) hi
  have ptest : ∀ t, realizable u v m ((i,t)::ps) ↔ (w ps).1 ≤ t ∧ t ≤ (w ps).2 :=
    fun t => floorWindowExact u v m i t ps inc rise sorted dp hi hp
  have rtest : ∀ t, realizable u v m ((i,t)::rs) ↔ (w rs).1 ≤ t ∧ t ≤ (w rs).2 :=
    fun t => floorWindowExact u v m i t rs inc rise sorted dr hi hr
  rw [continuationIff u v m i ps rs lp lr]
  constructor
  · intro h
    obtain ⟨_,pl,pu⟩ := windowEndpoints u v m i ps inc rise sorted dp hi hp
    obtain ⟨_,rl,ru⟩ := windowEndpoints u v m i rs inc rise sorted dr hi hr
    exact Prod.ext
      (Nat.le_antisymm ((ptest _).mp ((h _).mpr rl)).1 ((rtest _).mp ((h _).mp pl)).1)
      (Nat.le_antisymm ((rtest _).mp ((h _).mp pu)).2 ((ptest _).mp ((h _).mpr ru)).2)
  · intro eq t
    rw [ptest,rtest,eq]

/-- Window containment suffices for pruning: every continuation of the
narrower history is also feasible after the wider one. -/
theorem continuationDominance (u v : Nat → Nat) (m i : Nat) (ps rs : List (Nat × Nat))
    (lp : ∀ p ∈ ps, p.1 ≤ i) (lr : ∀ p ∈ rs, p.1 ≤ i)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j) (hi : i ≤ m)
    (hp : realizable u v m ps) (hr : realizable u v m rs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    (w rs).1 ≤ (w ps).1 → (w ps).2 ≤ (w rs).2 →
    ∀ qs : List (Nat × Nat), (∀ q ∈ qs, i ≤ q.1) →
      realizable u v m (ps ++ qs) → realizable u v m (rs ++ qs) := by
  intro w lo up qs right h
  obtain ⟨t,p,q⟩ := (cutIntersection u v m i ps qs lp right).mp h
  have dp := fun x hx => Nat.le_trans (lp x hx) hi
  have dr := fun x hx => Nat.le_trans (lr x hx) hi
  obtain ⟨a,b⟩ := (floorWindowExact u v m i t ps inc rise sorted dp hi hp).mp p
  refine (cutIntersection u v m i rs qs lr right).mpr ⟨t,?_,q⟩
  exact (floorWindowExact u v m i t rs inc rise sorted dr hi hr).mpr
    ⟨Nat.le_trans lo a,Nat.le_trans b up⟩

theorem continuationDominanceIff (u v : Nat → Nat) (m i : Nat) (ps rs : List (Nat × Nat))
    (lp : ∀ p ∈ ps, p.1 ≤ i) (lr : ∀ p ∈ rs, p.1 ≤ i)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j) (hi : i ≤ m)
    (hp : realizable u v m ps) (hr : realizable u v m rs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    (∀ qs : List (Nat × Nat), (∀ q ∈ qs, i ≤ q.1) →
      realizable u v m (ps ++ qs) → realizable u v m (rs ++ qs)) ↔
    (w rs).1 ≤ (w ps).1 ∧ (w ps).2 ≤ (w rs).2 := by
  intro w
  constructor
  · intro h
    have dp := fun x hx => Nat.le_trans (lp x hx) hi
    have dr := fun x hx => Nat.le_trans (lr x hx) hi
    obtain ⟨_,pl,pu⟩ := windowEndpoints u v m i ps inc rise sorted dp hi hp
    have transfer : ∀ t, realizable u v m ((i,t)::ps) →
        (w rs).1 ≤ t ∧ t ≤ (w rs).2 := by
      intro t ht
      apply (floorWindowExact u v m i t rs inc rise sorted dr hi hr).mp
      have test := h [(i,t)] (by simp)
      simp only [realizable, List.mem_append, List.mem_singleton] at test
      simp only [realizable, List.mem_cons, or_comm] at ht ⊢
      exact test ht
    exact ⟨(transfer _ pl).1,(transfer _ pu).2⟩
  · exact fun e => continuationDominance u v m i ps rs lp lr inc rise sorted hi hp hr e.1 e.2

/-- Containment survives moving the cut right without adding pins. -/
theorem windowContainmentLater (u v : Nat → Nat) (m i j : Nat) (ij : i ≤ j) (jm : j ≤ m) (ps rs : List (Nat × Nat))
    (lp : ∀ p ∈ ps, p.1 ≤ i) (lr : ∀ p ∈ rs, p.1 ≤ i)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j) (hi : i ≤ m)
    (hp : realizable u v m ps) (hr : realizable u v m rs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    let z := floorWindow j (leastFloor u j) (clipped v j)
    (w rs).1 ≤ (w ps).1 → (w ps).2 ≤ (w rs).2 →
    (z rs).1 ≤ (z ps).1 ∧ (z ps).2 ≤ (z rs).2 := by
  intro w z lo up
  apply (continuationDominanceIff u v m j ps rs
    (fun p h => Nat.le_trans (lp p h) ij) (fun p h => Nat.le_trans (lr p h) ij)
    inc rise sorted jm hp hr).mp
  intro qs right
  exact continuationDominance u v m i ps rs lp lr inc rise sorted hi hp hr lo up qs
    (fun q h => Nat.le_trans ij (right q h))

theorem windowContainmentAfterPins (u v : Nat → Nat) (m i j : Nat) (ij : i ≤ j) (jm : j ≤ m) (ps rs : List (Nat × Nat))
    (lp : ∀ p ∈ ps, p.1 ≤ i) (lr : ∀ p ∈ rs, p.1 ≤ i)
    (inc : ∀ j, j < m → u j ≤ u (j+1))
    (rise : ∀ j, j < m → v j ≤ v (j+1))
    (sorted : ∀ j, j ≤ m → v j ≤ u j) (hi : i ≤ m)
    (hp : realizable u v m ps) (hr : realizable u v m rs) :
    let w := floorWindow i (leastFloor u i) (clipped v i)
    let z := floorWindow j (leastFloor u j) (clipped v j)
    (w rs).1 ≤ (w ps).1 → (w ps).2 ≤ (w rs).2 →
    ∀ ts : List (Nat × Nat), (∀ t ∈ ts, i ≤ t.1 ∧ t.1 ≤ j) →
    realizable u v m (ps ++ ts) →
    realizable u v m (rs ++ ts) ∧
    (z (rs ++ ts)).1 ≤ (z (ps ++ ts)).1 ∧
    (z (ps ++ ts)).2 ≤ (z (rs ++ ts)).2 := by
  intro w z lo up ts bounds feasible
  have dom := continuationDominance u v m i ps rs lp lr inc rise sorted hi hp hr lo up
  have other := dom ts (fun t h => (bounds t h).1) feasible
  refine ⟨other,?_⟩
  have left : ∀ xs : List (Nat × Nat), (∀ x ∈ xs, x.1 ≤ i) →
      ∀ x ∈ xs ++ ts, x.1 ≤ j := by
    intro xs hx x h
    exact (List.mem_append.mp h).elim (fun a => Nat.le_trans (hx x a) ij)
      (fun b => (bounds x b).2)
  apply (continuationDominanceIff u v m j _ _ (left ps lp) (left rs lr)
    inc rise sorted jm feasible other).mp
  intro qs right
  rw [List.append_assoc,List.append_assoc]
  apply dom
  intro x h
  exact (List.mem_append.mp h).elim (fun a => (bounds x a).1)
    (fun b => Nat.le_trans ij (right x b))

/-- Once a feasible cut value is fixed, only the suffix needs testing. -/
theorem pinnedSuffix (u v : Nat → Nat) (m i t : Nat) (ps qs : List (Nat × Nat))
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, i ≤ q.1)
    (past : realizable u v m ((i,t)::ps)) :
    realizable u v m (((i,t)::ps) ++ qs) ↔ realizable u v m ((i,t)::qs) := by
  exact (spliceCut u v m i t ps qs left right).trans
    ⟨And.right,fun h => ⟨past,h⟩⟩

theorem pinnedHistories (u v : Nat → Nat) (m i t : Nat)
    (ps rs qs : List (Nat × Nat))
    (lp : ∀ p ∈ ps, p.1 ≤ i) (lr : ∀ p ∈ rs, p.1 ≤ i)
    (right : ∀ q ∈ qs, i ≤ q.1)
    (hp : realizable u v m ((i,t)::ps)) (hr : realizable u v m ((i,t)::rs)) :
    realizable u v m (((i,t)::ps) ++ qs) ↔ realizable u v m (((i,t)::rs) ++ qs) :=
  (pinnedSuffix u v m i t ps qs lp right hp).trans
    (pinnedSuffix u v m i t rs qs lr right hr).symm

/-- In sorted order the first two pins can be tested separately,
then the first discarded. The suffix may include equal indices. -/
theorem adjacentPinStep (u v : Nat → Nat) (m i j a b : Nat)
    (qs : List (Nat × Nat)) (ij : i ≤ j) (right : ∀ q ∈ qs, j ≤ q.1) :
    realizable u v m ((i,a)::(j,b)::qs) ↔
      realizable u v m [(i,a),(j,b)] ∧ realizable u v m ((j,b)::qs) := by
  have h := spliceCut u v m j b [(i,a)] qs (by simpa using ij) right
  have swap : ∀ ts, realizable u v m ((i,a)::(j,b)::ts) ↔
      realizable u v m ((j,b)::(i,a)::ts) := by
    intro ts
    simp only [realizable, List.forall_mem_cons]
    constructor <;> rintro ⟨z,⟨x,y,r⟩,rest⟩ <;> exact ⟨z,⟨y,x,r⟩,rest⟩
  rw [swap qs, swap []]
  exact h

/-- Test each consecutive pair and the terminal singleton. -/
def adjacentTests (u v : Nat → Nat) (m : Nat) (p : Nat × Nat) :
    List (Nat × Nat) → Prop
  | [] => realizable u v m [p]
  | q::qs => realizable u v m [p,q] ∧ adjacentTests u v m q qs

theorem adjacentTestsExact (u v : Nat → Nat) (m : Nat) (p : Nat × Nat)
    (qs : List (Nat × Nat))
    (sorted : (p::qs).Pairwise (fun x y => x.1 ≤ y.1)) :
    realizable u v m (p::qs) ↔ adjacentTests u v m p qs := by
  induction qs generalizing p with
  | nil => exact Iff.rfl
  | cons q qs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have step := adjacentPinStep u v m p.1 q.1 p.2 q.2 qs
      (first q (by simp)) (List.pairwise_cons.mp rest).1
    exact step.trans (and_congr_right fun _ => ih q rest)

/-- Every infeasible sorted list of length at least two has a
consecutive infeasible pair, including when indices repeat. -/
theorem badNeighbor (u v : Nat → Nat) (m : Nat) (p q : Nat × Nat)
    (qs : List (Nat × Nat))
    (sorted : (p::q::qs).Pairwise (fun x y => x.1 ≤ y.1))
    (bad : ¬ realizable u v m (p::q::qs)) :
    ∃ left a b right, p::q::qs = left ++ a::b::right ∧ ¬ realizable u v m [a,b] := by
  induction qs generalizing p q with
  | nil => exact ⟨[],p,q,[],rfl,bad⟩
  | cons r rs ih =>
    by_cases ok : realizable u v m [p,q]
    · obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
      have step := adjacentPinStep u v m p.1 q.1 p.2 q.2 (r::rs)
        (first q (by simp)) (List.pairwise_cons.mp rest).1
      obtain ⟨l,a,b,t,e,h⟩ := ih q r rest (fun f => bad (step.mpr ⟨ok,f⟩))
      exact ⟨p::l,a,b,t,congrArg (List.cons p) e,h⟩
    · exact ⟨[],p,q,r::rs,rfl,ok⟩

theorem consecutiveExact (u v : Nat → Nat) (m : Nat) (p q : Nat × Nat)
    (qs : List (Nat × Nat))
    (sorted : (p::q::qs).Pairwise (fun x y => x.1 ≤ y.1)) :
    realizable u v m (p::q::qs) ↔
    ∀ left a b right, p::q::qs = left ++ a::b::right → realizable u v m [a,b] := by
  constructor
  · rintro ⟨z,h,r⟩ left a b right eq
    rw [eq] at h
    refine ⟨z,?_,r⟩
    intro x hx
    apply h
    exact List.mem_append.mpr (.inr (by simp at hx; rcases hx with rfl | rfl <;> simp))
  · intro localTest
    apply Classical.byContradiction
    intro bad
    obtain ⟨l,a,b,t,e,h⟩ := badNeighbor u v m p q qs sorted bad
    exact h (localTest l a b t e)

/-- A single boundary pair suffices to join two feasible blocks.
Only the positions relative to the boundary matter. -/
theorem joinPinBlocks (u v : Nat → Nat) (m i j a b : Nat)
    (ps qs : List (Nat × Nat)) (ij : i ≤ j)
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, j ≤ q.1) :
    realizable u v m ((i,a)::(ps ++ (j,b)::qs)) ↔
      realizable u v m ((i,a)::ps) ∧ realizable u v m [(i,a),(j,b)] ∧
      realizable u v m ((j,b)::qs) := by
  have r : ∀ q ∈ (j,b)::qs, i ≤ q.1 :=
    List.forall_mem_cons.mpr ⟨ij,fun q h => Nat.le_trans ij (right q h)⟩
  rw [spliceCut u v m i a ps _ left r, adjacentPinStep u v m i j a b qs ij right]

/-- Inserting a pin in a feasible gap only requires the two
replacement pairs, even if some of the positions coincide. -/
theorem insertPinExact (u v : Nat → Nat) (m i j k a b c : Nat)
    (ps qs : List (Nat × Nat)) (ij : i ≤ j) (jk : j ≤ k)
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, k ≤ q.1)
    (old : realizable u v m ((i,a)::(ps ++ (k,c)::qs))) :
    realizable u v m ((i,a)::(ps ++ (j,b)::(k,c)::qs)) ↔
      realizable u v m [(i,a),(j,b)] ∧ realizable u v m [(j,b),(k,c)] := by
  obtain ⟨l,_,r⟩ := (joinPinBlocks u v m i k a c ps qs
    (Nat.le_trans ij jk) left right).mp old
  have h : ∀ q ∈ (k,c)::qs, j ≤ q.1 :=
    List.forall_mem_cons.mpr ⟨jk,fun q h => Nat.le_trans jk (right q h)⟩
  rw [joinPinBlocks u v m i j a b ps _ ij left h, adjacentPinStep u v m j k b c qs jk right]
  exact ⟨fun t => ⟨t.2.1,t.2.2.1⟩,fun t => ⟨l,t.1,t.2,r⟩⟩

theorem insertTwoPins (u v : Nat → Nat) (m i j k l a b c d : Nat)
    (ps qs : List (Nat × Nat)) (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, l ≤ q.1)
    (old : realizable u v m ((i,a)::(ps ++ (l,d)::qs))) :
    realizable u v m ((i,a)::(ps ++ (j,b)::(k,c)::(l,d)::qs)) ↔
      realizable u v m [(i,a),(j,b)] ∧ realizable u v m [(j,b),(k,c)] ∧
      realizable u v m [(k,c),(l,d)] := by
  obtain ⟨p,_,q⟩ := (joinPinBlocks u v m i l a d ps qs
    (Nat.le_trans ij (Nat.le_trans jk kl)) left right).mp old
  have r : ∀ x ∈ (l,d)::qs, k ≤ x.1 :=
    List.forall_mem_cons.mpr ⟨kl,fun x h => Nat.le_trans kl (right x h)⟩
  have t : ∀ x ∈ (k,c)::(l,d)::qs, j ≤ x.1 :=
    List.forall_mem_cons.mpr ⟨jk,fun x h => Nat.le_trans jk (r x h)⟩
  rw [joinPinBlocks u v m i j a b ps _ ij left t, adjacentPinStep u v m j k b c _ jk r,
    adjacentPinStep u v m k l c d qs kl right]
  simp only [p,q,true_and,and_true]

/-- An arbitrary block between two fixed pins can be checked
independently of both outer histories. -/
theorem insertBlockExact (u v : Nat → Nat) (m i k a c : Nat)
    (ps ts qs : List (Nat × Nat)) (ik : i ≤ k)
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, k ≤ q.1)
    (mid : ∀ t ∈ ts, i ≤ t.1 ∧ t.1 ≤ k)
    (old : realizable u v m ((i,a)::(ps ++ (k,c)::qs))) :
    realizable u v m ((i,a)::(ps ++ (k,c)::(ts ++ qs))) ↔
      realizable u v m ((k,c)::(i,a)::ts) := by
  obtain ⟨l,_,r⟩ := (joinPinBlocks u v m i k a c ps qs ik left right).mp old
  have after : ∀ x ∈ (k,c)::(ts ++ qs), i ≤ x.1 := by
    refine List.forall_mem_cons.mpr ⟨ik,?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => (mid x h).1)
      (fun h => Nat.le_trans ik (right x h))
  have before : ∀ x ∈ (i,a)::ts, x.1 ≤ k :=
    List.forall_mem_cons.mpr ⟨ik,fun x h => (mid x h).2⟩
  have swap : realizable u v m ((i,a)::(k,c)::(ts ++ qs)) ↔
      realizable u v m ((k,c)::(((i,a)::ts) ++ qs)) := by
    simp only [List.cons_append,realizable,List.forall_mem_cons]
    constructor <;> rintro ⟨z,⟨x,y,h⟩,rest⟩ <;> exact ⟨z,⟨y,x,h⟩,rest⟩
  rw [spliceCut u v m i a ps _ left after,swap,spliceCut u v m k c _ qs before right]
  simp only [l,r,true_and,and_true]

theorem sortedInsertionTests (u v : Nat → Nat) (m i k a c : Nat)
    (ps ts qs : List (Nat × Nat)) (ik : i ≤ k)
    (left : ∀ p ∈ ps, p.1 ≤ i) (right : ∀ q ∈ qs, k ≤ q.1)
    (mid : ∀ t ∈ ts, i ≤ t.1 ∧ t.1 ≤ k)
    (old : realizable u v m ((i,a)::(ps ++ (k,c)::qs)))
    (sorted : ((i,a)::(ts ++ [(k,c)])).Pairwise (fun x y => x.1 ≤ y.1)) :
    realizable u v m ((i,a)::(ps ++ (k,c)::(ts ++ qs))) ↔
      adjacentTests u v m (i,a) (ts ++ [(k,c)]) := by
  rw [insertBlockExact u v m i k a c ps ts qs ik left right mid old,
    ← adjacentTestsExact u v m (i,a) _ sorted]
  have mem : ∀ x, x ∈ (k,c)::(i,a)::ts ↔ x ∈ (i,a)::(ts ++ [(k,c)]) := by
    intro x
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
    exact ⟨fun h => h.elim (fun e => .inr (.inr e))
      (fun r => r.imp_right Or.inl),fun h => h.elim (fun e => .inr (.inl e))
      (fun r => r.elim (fun e => .inr (.inr e)) Or.inl)⟩
  constructor
  · rintro ⟨z,h,r⟩
    exact ⟨z,fun x hx => h x ((mem x).mpr hx),r⟩
  · rintro ⟨z,h,r⟩
    exact ⟨z,fun x hx => h x ((mem x).mp hx),r⟩

/-- Two-pin Helly property, without an ordering assumption.
The diagonal tests handle singleton lists. -/
theorem pinHelly (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (ne : ps ≠ []) :
    realizable u v m ps ↔ ∀ p ∈ ps, ∀ q ∈ ps, realizable u v m [p,q] := by
  constructor
  · rintro ⟨z,h,r⟩ p hp q hq
    refine ⟨z,?_,r⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact h _ hp
    · exact h _ hq
  intro pairs
  let cmp := fun x y : Nat × Nat => decide (x.1 ≤ y.1)
  have sorted := List.pairwise_mergeSort (le := cmp)
    (by intro a b c; simp [cmp]; omega)
    (by intro a b; simp [cmp]; omega) ps
  have build : ∀ xs : List (Nat × Nat), xs.Pairwise (fun x y => cmp x y = true) →
      (∀ x, x ∈ xs ↔ x ∈ ps) → realizable u v m ps := by
    intro xs order mem
    have feasible : realizable u v m xs := by
      cases xs with
      | nil =>
        cases ps with
        | nil => exact False.elim (ne rfl)
        | cons p ts => exact False.elim (by simpa using mem p)
      | cons p ts =>
        have hp := (mem p).mp (by simp)
        cases ts with
        | nil =>
          obtain ⟨z,h,r⟩ := pairs p hp p hp
          exact ⟨z,fun x hx => h x (List.mem_cons_of_mem _ hx),r⟩
        | cons q qs =>
          apply (consecutiveExact u v m p q qs (by simpa [cmp] using order)).mpr
          intro l a b t eq
          exact pairs a ((mem a).mp (by rw [eq]; simp)) b ((mem b).mp (by rw [eq]; simp))
    obtain ⟨z,h,r⟩ := feasible
    exact ⟨z,fun x hx => h x ((mem x).mpr hx),r⟩
  exact build _ sorted (fun _ => List.mem_mergeSort)

/-- Each pair of blocks may use a different witness. -/
theorem blockHelly (u v : Nat → Nat) (m : Nat) (bs : List (List (Nat × Nat)))
    (ne : bs ≠ []) :
    realizable u v m bs.flatten ↔
      ∀ a ∈ bs, ∀ b ∈ bs, realizable u v m (a ++ b) := by
  constructor
  · rintro ⟨z,h,r⟩ a ha b hb
    refine ⟨z,?_,r⟩
    intro x hx
    apply h
    exact List.mem_flatten.mpr ((List.mem_append.mp hx).elim
      (fun t => ⟨a,ha,t⟩) (fun t => ⟨b,hb,t⟩))
  intro pairs
  by_cases empty : bs.flatten = []
  · rw [empty]
    cases bs with
    | nil => exact False.elim (ne rfl)
    | cons a rest =>
      obtain ⟨z,_,r⟩ := pairs a (by simp) a (by simp)
      exact ⟨z,by simp,r⟩
  apply (pinHelly u v m _ empty).mpr
  intro x hx y hy
  obtain ⟨a,ha,xa⟩ := List.mem_flatten.mp hx
  obtain ⟨b,hb,yb⟩ := List.mem_flatten.mp hy
  obtain ⟨z,h,r⟩ := pairs a ha b hb
  refine ⟨z,?_,r⟩
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact h _ (List.mem_append.mpr (.inl xa))
  · exact h _ (List.mem_append.mpr (.inr yb))

theorem extendBlocks (u v : Nat → Nat) (m : Nat) (bs : List (List (Nat × Nat)))
    (ne : bs ≠ []) (old : realizable u v m bs.flatten) (p : List (Nat × Nat)) :
    realizable u v m (p ++ bs.flatten) ↔
      ∀ b ∈ bs, realizable u v m (p ++ b) := by
  have h := blockHelly u v m (p::bs) (by simp)
  change realizable u v m (p ++ bs.flatten) ↔ _ at h
  rw [h]
  constructor
  · exact fun all b hb => all p (by simp) b (List.mem_cons_of_mem _ hb)
  intro tests a ha b hb
  rcases List.mem_cons.mp ha with rfl | ta
  · rcases List.mem_cons.mp hb with rfl | tb
    · obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil bs ne
      obtain ⟨z,hz,r⟩ := tests c hc
      exact ⟨z,fun x hx => hz x (List.mem_append.mpr (.inl
        ((List.mem_append.mp hx).elim id id))),r⟩
    · exact tests b tb
  rcases List.mem_cons.mp hb with rfl | tb
  · obtain ⟨z,hz,r⟩ := tests a ta
    exact ⟨z,fun x hx => hz x (List.mem_append.mpr (List.mem_append.mp hx).symm),r⟩
  exact (blockHelly u v m bs ne).mp old a ta b tb

/-- Two internally feasible families merge exactly when all
cross-family pairs are feasible. -/
theorem mergeBlocks (u v : Nat → Nat) (m : Nat) (as' bs : List (List (Nat × Nat)))
    (na : as' ≠ []) (nb : bs ≠ [])
    (a : realizable u v m as'.flatten) (b : realizable u v m bs.flatten) :
    realizable u v m (as'.flatten ++ bs.flatten) ↔
      ∀ x ∈ as', ∀ y ∈ bs, realizable u v m (x ++ y) := by
  have swap : ∀ x y, realizable u v m (x ++ y) ↔ realizable u v m (y ++ x) := by
    intro x y
    constructor <;> rintro ⟨z,h,r⟩ <;>
      exact ⟨z,fun t ht => h t (List.mem_append.mpr (List.mem_append.mp ht).symm),r⟩
  rw [extendBlocks u v m bs nb b]
  constructor
  · intro test x hx y hy
    have h := (extendBlocks u v m as' na a y).mp ((swap _ _).mp (test y hy))
    exact (swap _ _).mp (h x hx)
  · intro test y hy
    exact (swap _ _).mpr ((extendBlocks u v m as' na a y).mpr
      (fun x hx => (swap _ _).mp (test x hx y hy)))

/-- A failed merge has a two-pin witness crossing the partition. -/
theorem crossPinConflict (u v : Nat → Nat) (m : Nat) (ps qs : List (Nat × Nat))
    (p : realizable u v m ps) (q : realizable u v m qs) :
    ¬ realizable u v m (ps ++ qs) ↔
      ∃ x ∈ ps, ∃ y ∈ qs, ¬ realizable u v m [x,y] := by
  have restrict : ∀ ts, realizable u v m ts → ∀ x ∈ ts, ∀ y ∈ ts,
      realizable u v m [x,y] := by
    intro ts ht x hx
    exact (pinHelly u v m ts (by intro e; rw [e] at hx; simp at hx)).mp ht x hx
  constructor
  · intro bad
    have ne : ps ++ qs ≠ [] := by
      intro e
      obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp e
      rw [e] at bad
      exact bad (a ▸ p)
    apply Classical.byContradiction
    intro no
    have cross : ∀ x ∈ ps, ∀ y ∈ qs, realizable u v m [x,y] :=
      fun x hx y hy => Classical.byContradiction fun h => no ⟨x,hx,y,hy,h⟩
    apply bad
    apply (pinHelly u v m _ ne).mpr
    intro x hx y hy
    rcases List.mem_append.mp hx with a | a <;> rcases List.mem_append.mp hy with b | b
    · exact restrict ps p x a y b
    · exact cross x a y b
    · obtain ⟨z,h,r⟩ := cross y b x a
      refine ⟨z,?_,r⟩
      intro t ht
      apply h
      simpa [or_comm] using ht
    · exact restrict qs q x a y b
  · rintro ⟨x,hx,y,hy,bad⟩ h
    exact bad (restrict _ h x (List.mem_append.mpr (.inl hx)) y (List.mem_append.mpr (.inr hy)))

/-- A single new pin can be rejected by one old pin, provided
both sides are individually feasible. -/
theorem insertionConflict (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (x : Nat × Nat) (old : realizable u v m ps) (single : realizable u v m [x]) :
    ¬ realizable u v m (x::ps) ↔ ∃ y ∈ ps, ¬ realizable u v m [x,y] := by
  simpa using crossPinConflict u v m [x] ps single old

/-- Any repair by deletion must hit every conflicting pair. -/
theorem deletionCover (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (keep : Nat × Nat → Bool) (ne : ps.filter keep ≠ []) :
    realizable u v m (ps.filter keep) ↔
    ∀ x ∈ ps, ∀ y ∈ ps, ¬ realizable u v m [x,y] → keep x = false ∨ keep y = false := by
  rw [pinHelly u v m _ ne]
  constructor
  · intro h x hx y hy bad
    cases a : keep x <;> cases b : keep y <;> simp
    exact bad (h x (List.mem_filter.mpr ⟨hx,a⟩) y (List.mem_filter.mpr ⟨hy,b⟩))
  · intro h x hx y hy
    obtain ⟨px,kx⟩ := List.mem_filter.mp hx
    obtain ⟨py,ky⟩ := List.mem_filter.mp hy
    apply Classical.byContradiction
    intro bad
    simpa [kx,ky] using h x px y py bad

/-- If the empty system is feasible the vertex cover criterion
extends to deletion of the entire list. -/
theorem repairExact (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (base : realizable u v m []) (keep : Nat × Nat → Bool) :
    realizable u v m (ps.filter keep) ↔
    ∀ x ∈ ps, ∀ y ∈ ps, ¬ realizable u v m [x,y] → keep x = false ∨ keep y = false := by
  by_cases h : ps.filter keep = []
  · rw [h]
    refine iff_of_true base ?_
    intro x hx y _ _
    left
    cases k : keep x with
    | false => rfl
    | true =>
      have mem := List.mem_filter.mpr ⟨hx,k⟩
      rw [h] at mem
      simp at mem
  exact deletionCover u v m ps keep h

/-- A feasible selection is maximal precisely when the retained pins
block every individually feasible discarded pin. -/
theorem maximalRepair (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (keep : Nat × Nat → Bool) (old : realizable u v m (ps.filter keep)) :
    (∀ x ∈ ps, keep x = false → ¬ realizable u v m (x :: ps.filter keep)) ↔
    ∀ x ∈ ps, keep x = false → realizable u v m [x] →
      ∃ y ∈ ps, keep y = true ∧ ¬ realizable u v m [x,y] := by
  constructor
  · intro h x hx drop single
    obtain ⟨y,hy,bad⟩ := (insertionConflict u v m _ x old single).mp (h x hx drop)
    obtain ⟨mem,k⟩ := List.mem_filter.mp hy
    exact ⟨y,mem,k,bad⟩
  · intro h x hx drop added
    have single : realizable u v m [x] := by
      obtain ⟨w,hw⟩ := added
      exact ⟨w,by grind⟩
    obtain ⟨y,hy,k,bad⟩ := h x hx drop single
    exact (insertionConflict u v m _ x old single).mpr
      ⟨y,List.mem_filter.mpr ⟨hy,k⟩,bad⟩ added

/-- Any competing feasible selection containing all retained pins
is contained in a maximal repair. -/
theorem repairDominance (u v : Nat → Nat) (m : Nat) (ps : List (Nat × Nat))
    (keep : Nat × Nat → Bool)
    (maximal : ∀ x ∈ ps, keep x = false → ¬ realizable u v m (x :: ps.filter keep))
    (qs : List (Nat × Nat)) (feasible : realizable u v m qs)
    (within : ∀ x ∈ qs, x ∈ ps) (extendsOld : ∀ x ∈ ps.filter keep, x ∈ qs) :
    ∀ x ∈ qs, x ∈ ps.filter keep := by
  intro x hx
  refine List.mem_filter.mpr ⟨within x hx,?_⟩
  cases k : keep x with
  | true => rfl
  | false =>
    apply False.elim
    apply maximal x (within x hx) k
    obtain ⟨y,pins,rest⟩ := feasible
    refine ⟨y,?_,rest⟩
    intro p hp
    apply pins
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hx
    · exact extendsOld p hp

/-- Greedily extend any feasible seed by a maximal subset of the candidates.
A rejected pin stays impossible after later insertions. -/
theorem extendRepair (u v : Nat → Nat) (m : Nat) (ps seed : List (Nat × Nat))
    (ok : realizable u v m seed) :
    ∃ qs, realizable u v m qs ∧ (∀ x ∈ seed, x ∈ qs) ∧
      (∀ x ∈ qs, x ∈ seed ∨ x ∈ ps) ∧
      ∀ x ∈ ps, x ∉ qs → ¬ realizable u v m (x :: qs) := by
  induction ps generalizing seed with
  | nil => exact ⟨seed,ok,fun _ h => h,fun _ h => .inl h,by simp⟩
  | cons p ps ih =>
    by_cases add : realizable u v m (p :: seed)
    · obtain ⟨qs,h,inc,sub,maximal⟩ := ih _ add
      refine ⟨qs,h,fun x hx => inc x (List.mem_cons_of_mem _ hx),?_,?_⟩
      · intro x hx
        specialize sub x hx
        simp only [List.mem_cons] at sub ⊢
        grind
      · intro x hx absent
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact False.elim (absent (inc _ (by simp)))
        · exact maximal x hmem absent
    · obtain ⟨qs,h,inc,sub,maximal⟩ := ih seed ok
      refine ⟨qs,h,inc,fun x hx => (sub x hx).imp_right (List.mem_cons_of_mem _),?_⟩
      intro x hx absent
      rcases List.mem_cons.mp hx with rfl | hmem
      · rintro ⟨y,pins,rest⟩
        apply add
        refine ⟨y,?_,rest⟩
        intro t ht
        apply pins
        exact List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right (inc t))
      · exact maximal x hmem absent

/-- For a feasible incoming batch the unique largest compatible
part of a feasible old list consists of pins with no cross conflict. -/
theorem batchRepair (u v : Nat → Nat) (m : Nat) (old batch : List (Nat × Nat))
    (left : realizable u v m old) (right : realizable u v m batch)
    (qs : List (Nat × Nat)) (sub : ∀ x ∈ qs, x ∈ old) :
    realizable u v m (batch ++ qs) ↔
      ∀ x ∈ qs, ∀ y ∈ batch, realizable u v m [y,x] := by
  have part : realizable u v m qs := by
    obtain ⟨w,pins,rest⟩ := left
    exact ⟨w,fun x hx => pins x (sub x hx),rest⟩
  have cross := crossPinConflict u v m batch qs right part
  constructor
  · intro good x hx y hy
    exact Classical.byContradiction fun bad => cross.mpr ⟨y,hy,x,hx,bad⟩ good
  · intro compatible
    apply Classical.byContradiction
    intro bad
    obtain ⟨y,hy,x,hx,h⟩ := cross.mp bad
    exact h (compatible x hx y hy)

/-- The pins surviving every cross test form the greatest feasible
retained subset. This works with duplicate pins as well. -/
theorem greatestBatchRepair (u v : Nat → Nat) (m : Nat) (old batch : List (Nat × Nat))
    (left : realizable u v m old) (right : realizable u v m batch) :
    ∃ kept : List (Nat × Nat), kept.Sublist old ∧ realizable u v m (batch ++ kept) ∧
      ∀ qs : List (Nat × Nat), (∀ x ∈ qs, x ∈ old) →
        (realizable u v m (batch ++ qs) ↔ ∀ x ∈ qs, x ∈ kept) := by
  classical
  let keep := fun x => decide (∀ y ∈ batch, realizable u v m [y,x])
  refine ⟨old.filter keep,List.filter_sublist,?_,?_⟩
  · apply (batchRepair u v m old batch left right _ (fun _ h => (List.mem_filter.mp h).1)).mpr
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro qs sub
    rw [batchRepair u v m old batch left right qs sub]
    constructor
    · intro h x hx
      exact List.mem_filter.mpr ⟨sub x hx,decide_eq_true (h x hx)⟩
    · intro h x hx
      exact of_decide_eq_true (List.mem_filter.mp (h x hx)).2

/-- For jointly feasible arrivals the greatest retained set is the
intersection of the two separate repairs. -/
theorem batchIntersection (u v : Nat → Nat) (m : Nat) (old a b qs : List (Nat × Nat))
    (left : realizable u v m old) (joint : realizable u v m (a ++ b))
    (sub : ∀ x ∈ qs, x ∈ old) :
    realizable u v m ((a ++ b) ++ qs) ↔
      realizable u v m (a ++ qs) ∧ realizable u v m (b ++ qs) := by
  obtain ⟨w,pins,rest⟩ := joint
  have ha : realizable u v m a :=
    ⟨w,fun x hx => pins x (List.mem_append.mpr (.inl hx)),rest⟩
  have hb : realizable u v m b :=
    ⟨w,fun x hx => pins x (List.mem_append.mpr (.inr hx)),rest⟩
  rw [batchRepair u v m old _ left ⟨w,pins,rest⟩ qs sub,
    batchRepair u v m old _ left ha qs sub,batchRepair u v m old _ left hb qs sub]
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x hx y (List.mem_append.mpr (.inl hy)),
      fun x hx y hy => h x hx y (List.mem_append.mpr (.inr hy))⟩
  · rintro ⟨p,q⟩ x hx y hy
    exact (List.mem_append.mp hy).elim (p x hx y) (q x hx y)

/-- Pairwise compatibility with each arriving batch suffices for
the whole stream, assuming the stream itself is feasible. -/
theorem streamRepair (u v : Nat → Nat) (m : Nat) (old qs : List (Nat × Nat))
    (left : realizable u v m old) (sub : ∀ x ∈ qs, x ∈ old)
    (bs : List (List (Nat × Nat))) (joint : realizable u v m bs.flatten) :
    realizable u v m (bs.flatten ++ qs) ↔ ∀ b ∈ bs, realizable u v m (b ++ qs) := by
  induction bs with
  | nil =>
    obtain ⟨w,pins,rest⟩ := left
    simp only [List.flatten_nil,List.nil_append]
    exact iff_of_true ⟨w,fun x hx => pins x (sub x hx),rest⟩ (by simp)
  | cons b bs ih =>
    rw [List.flatten_cons] at joint ⊢
    rw [batchIntersection u v m old b bs.flatten qs left joint sub]
    obtain ⟨w,pins,rest⟩ := joint
    have tail : realizable u v m bs.flatten :=
      ⟨w,fun x hx => pins x (List.mem_append.mpr (.inr hx)),rest⟩
    rw [ih tail]
    simp

/-- Lift the two-pin criterion to batches. Diagonal tests include
individual feasibility, and the base case covers empty batches. -/
theorem batchHelly (u v : Nat → Nat) (m : Nat) (bs : List (List (Nat × Nat)))
    (base : realizable u v m []) :
    realizable u v m bs.flatten ↔
      ∀ a ∈ bs, ∀ b ∈ bs, realizable u v m (a ++ b) := by
  constructor
  · rintro ⟨w,pins,rest⟩ a ha b hb
    refine ⟨w,?_,rest⟩
    intro x hx
    apply pins
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_flatten.mpr ⟨a,ha,h⟩
    · exact List.mem_flatten.mpr ⟨b,hb,h⟩
  · intro pairs
    by_cases empty : bs.flatten = []
    · rw [empty]
      exact base
    apply (pinHelly u v m _ empty).mpr
    intro x hx y hy
    obtain ⟨a,ha,xa⟩ := List.mem_flatten.mp hx
    obtain ⟨b,hb,yb⟩ := List.mem_flatten.mp hy
    obtain ⟨w,pins,rest⟩ := pairs a ha b hb
    refine ⟨w,?_,rest⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact pins _ (List.mem_append.mpr (.inl xa))
    · have eq := List.mem_singleton.mp hz
      subst z
      exact pins _ (List.mem_append.mpr (.inr yb))

/-- Simultaneous repair with an arbitrary finite stream. Pair tests
detect failures even when the arrivals are not jointly feasible. -/
theorem streamCriterion (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (old : realizable u v m qs) (bs : List (List (Nat × Nat))) :
    realizable u v m (bs.flatten ++ qs) ↔
      (∀ a ∈ bs, ∀ b ∈ bs, realizable u v m (a ++ b)) ∧
      (∀ b ∈ bs, realizable u v m (b ++ qs)) := by
  have base : realizable u v m [] := by
    obtain ⟨w,_,rest⟩ := old
    exact ⟨w,by simp,rest⟩
  have test := batchHelly u v m bs base
  have repair := streamRepair u v m qs qs old (fun _ h => h) bs
  constructor
  · intro h
    have joint : realizable u v m bs.flatten := by
      obtain ⟨w,pins,rest⟩ := h
      exact ⟨w,fun x hx => pins x (List.mem_append.mpr (.inl hx)),rest⟩
    exact ⟨test.mp joint,(repair joint).mp h⟩
  · rintro ⟨pairs,singles⟩
    exact (repair (test.mpr pairs)).mpr singles

/-- Deleting batches restores feasibility exactly when every
incompatible pair and every batch conflicting with the seed is hit. -/
theorem batchDeletion (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (old : realizable u v m qs) (bs : List (List (Nat × Nat)))
    (keep : List (Nat × Nat) → Bool) :
    realizable u v m ((bs.filter keep).flatten ++ qs) ↔
      (∀ a ∈ bs, ∀ b ∈ bs, ¬ realizable u v m (a ++ b) →
        keep a = false ∨ keep b = false) ∧
      (∀ b ∈ bs, ¬ realizable u v m (b ++ qs) → keep b = false) := by
  rw [streamCriterion u v m qs old]
  simp only [List.mem_filter]
  grind

/-- A feasible stream rejects a new batch precisely when it conflicts
with the fixed seed or with one earlier batch. -/
theorem batchInsertion (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs)) (a : List (Nat × Nat)) :
    ¬ realizable u v m ((a :: bs).flatten ++ qs) ↔
      ¬ realizable u v m (a ++ qs) ∨ ∃ b ∈ bs, ¬ realizable u v m (a ++ b) := by
  have prev := (streamCriterion u v m qs seed bs).mp old
  have swap : ∀ b, realizable u v m (a ++ b) → realizable u v m (b ++ a) := by
    rintro b ⟨w,pins,rest⟩
    exact ⟨w,fun x hx => pins x (List.mem_append.mpr (List.mem_append.mp hx).symm),rest⟩
  rw [streamCriterion u v m qs seed]
  constructor
  · intro bad
    by_cases ha : realizable u v m (a ++ qs)
    · right
      apply Classical.byContradiction
      intro none
      have all : ∀ b ∈ bs, realizable u v m (a ++ b) :=
        fun b hb => Classical.byContradiction fun h => none ⟨b,hb,h⟩
      have self : realizable u v m (a ++ a) := by
        obtain ⟨w,pins,rest⟩ := ha
        exact ⟨w,fun x hx => pins x (List.mem_append.mpr (.inl (by simpa using hx))),rest⟩
      apply bad
      simp only [List.mem_cons]
      grind
    · exact .inl ha
  · rintro (bad | ⟨b,hb,bad⟩) h
    · exact bad (h.2 a (by simp))
    · exact bad (h.1 a (by simp) b (by simp [hb]))

/-- After an individually compatible arrival, retaining precisely
the old batches compatible with it gives the greatest repair. -/
theorem greatestStreamRepair (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs)) (a : List (Nat × Nat))
    (single : realizable u v m (a ++ qs)) :
    ∃ kept : List (List (Nat × Nat)), kept.Sublist bs ∧
      realizable u v m ((a :: kept).flatten ++ qs) ∧
      ∀ ts : List (List (Nat × Nat)), (∀ b ∈ ts, b ∈ bs) →
        (realizable u v m ((a :: ts).flatten ++ qs) ↔ ∀ b ∈ ts, b ∈ kept) := by
  classical
  let keep := fun b => decide (realizable u v m (a ++ b))
  have test : ∀ ts : List (List (Nat × Nat)), (∀ b ∈ ts, b ∈ bs) →
      (realizable u v m ((a :: ts).flatten ++ qs) ↔ ∀ b ∈ ts, b ∈ bs.filter keep) := by
    intro ts sub
    have prev := (streamCriterion u v m qs seed bs).mp old
    have good := (streamCriterion u v m qs seed ts).mpr
      ⟨fun x hx y hy => prev.1 x (sub x hx) y (sub y hy),fun x hx => prev.2 x (sub x hx)⟩
    have reject := batchInsertion u v m qs seed ts good a
    constructor
    · intro h b hb
      refine List.mem_filter.mpr ⟨sub b hb,?_⟩
      apply decide_eq_true
      exact Classical.byContradiction fun bad => reject.mpr (.inr ⟨b,hb,bad⟩) h
    · intro h
      apply Classical.byContradiction
      intro bad
      rcases reject.mp bad with impossible | ⟨b,hb,conflict⟩
      · exact impossible single
      · exact conflict (of_decide_eq_true (List.mem_filter.mp (h b hb)).2)
  exact ⟨bs.filter keep,List.filter_sublist,
    (test _ (fun _ h => (List.mem_filter.mp h).1)).mpr (fun _ h => h),test⟩

/-- A whole feasible incoming stream can be repaired in one step.
The greatest retained set is determined by tests against single arrivals. -/
theorem greatestMultiRepair (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    ∃ kept : List (List (Nat × Nat)), kept.Sublist bs ∧
      realizable u v m (arrivals.flatten ++ (kept.flatten ++ qs)) ∧
      ∀ b ∈ bs, (b ∈ kept ↔ ∀ a ∈ arrivals, realizable u v m (a ++ (b ++ qs))) := by
  obtain ⟨kept,sub,good,test⟩ := greatestStreamRepair u v m qs seed bs old _ incoming
  refine ⟨kept,sub,by simpa using good,?_⟩
  intro b hb
  have single := (streamCriterion u v m qs seed bs).mp old |>.2 b hb
  have joint : realizable u v m arrivals.flatten := by
    obtain ⟨w,pins,rest⟩ := incoming
    exact ⟨w,fun x hx => pins x (List.mem_append.mpr (.inl hx)),rest⟩
  have h := test [b] (by simpa using hb)
  have stream := streamRepair u v m (b ++ qs) (b ++ qs) single (fun _ h => h) arrivals joint
  simpa [List.append_assoc] using h.symm.trans (by simpa [List.append_assoc] using stream :
    realizable u v m ((arrivals.flatten :: [b]).flatten ++ qs) ↔
      ∀ a ∈ arrivals, realizable u v m (a ++ (b ++ qs)))

/-- Two independently feasible streams can be merged exactly
when all cross pairs can coexist with the seed. -/
theorem streamMerge (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    realizable u v m (arrivals.flatten ++ (bs.flatten ++ qs)) ↔
      ∀ a ∈ arrivals, ∀ b ∈ bs, realizable u v m (a ++ (b ++ qs)) := by
  obtain ⟨kept,_,good,test⟩ := greatestMultiRepair u v m qs seed bs arrivals old incoming
  constructor
  · rintro ⟨w,pins,rest⟩ a ha b hb
    refine ⟨w,?_,rest⟩
    intro x hx
    apply pins
    simp only [List.mem_append] at hx ⊢
    exact hx.imp (fun h => List.mem_flatten.mpr ⟨a,ha,h⟩)
      (fun h => h.imp_left fun t => List.mem_flatten.mpr ⟨b,hb,t⟩)
  · intro pairs
    obtain ⟨w,pins,rest⟩ := good
    refine ⟨w,?_,rest⟩
    intro x hx
    apply pins
    simp only [List.mem_append] at hx ⊢
    refine hx.imp_right (fun h => h.imp_left ?_)
    intro xb
    obtain ⟨b,hb,hx⟩ := List.mem_flatten.mp xb
    exact List.mem_flatten.mpr ⟨b,(test b hb).mpr (fun a ha => pairs a ha b hb),hx⟩

theorem streamMergeCover (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    ∀ keepB keepA : List (Nat × Nat) → Bool,
    realizable u v m ((arrivals.filter keepA).flatten ++ ((bs.filter keepB).flatten ++ qs)) ↔
    ∀ a ∈ arrivals, ∀ b ∈ bs, ¬ realizable u v m (a ++ (b ++ qs)) →
      keepA a = false ∨ keepB b = false := by
  intro keepB keepA
  have restrict : ∀ ts : List (List (Nat × Nat)), realizable u v m (ts.flatten ++ qs) →
      ∀ keep : List (Nat × Nat) → Bool, realizable u v m ((ts.filter keep).flatten ++ qs) := by
    intro ts good keep
    obtain ⟨pairs,singles⟩ := (streamCriterion u v m qs seed ts).mp good
    exact (streamCriterion u v m qs seed _).mpr
      ⟨fun a ha b hb => pairs a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
       fun b hb => singles b (List.mem_filter.mp hb).1⟩
  rw [streamMerge u v m qs seed _ _ (restrict _ old keepB) (restrict _ incoming keepA)]
  simp only [List.mem_filter]
  grind

/-- With one deletion mask fixed, the greatest compatible mask
on the other side is obtained by testing only retained neighbors. -/
theorem optimalResponse (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    ∀ keepB : List (Nat × Nat) → Bool, ∃ best : List (Nat × Nat) → Bool,
      ∀ keepA : List (Nat × Nat) → Bool,
      realizable u v m ((arrivals.filter keepA).flatten ++ ((bs.filter keepB).flatten ++ qs)) ↔
      ∀ a ∈ arrivals, keepA a = true → best a = true := by
  classical
  intro keepB
  let safe := fun a => ∀ b ∈ bs, keepB b = true → realizable u v m (a ++ (b ++ qs))
  refine ⟨fun a => decide (safe a),?_⟩
  intro keepA
  rw [streamMergeCover u v m qs seed bs arrivals old incoming keepB keepA]
  simp only [decide_eq_true_eq,safe]
  grind

/-- The feasible selections form a lattice under opposite
orders on the two streams. -/
theorem mergeLattice (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ b a d c, feasible b a → feasible d c →
      feasible (fun x => b x && d x) (fun x => a x || c x) ∧
      feasible (fun x => b x || d x) (fun x => a x && c x) := by
  dsimp only
  intro b a d c first second
  have cover := streamMergeCover u v m qs seed bs arrivals old incoming
  rw [cover] at first second
  constructor <;> rw [cover] <;> intro x hx y hy bad <;>
    specialize first x hx y hy bad <;> specialize second x hx y hy bad <;> grind

def retainedWeight {T : Type} (xs : List T) (w : T → Nat) (keep : T → Bool) :=
  (xs.map (fun x => if keep x then w x else 0)).sum

theorem weightModular {T : Type} (xs : List T) (w : T → Nat) (b d : T → Bool) :
    retainedWeight xs w (fun x => b x && d x) + retainedWeight xs w (fun x => b x || d x) =
    retainedWeight xs w b + retainedWeight xs w d := by
  unfold retainedWeight
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have point : ∀ a c : Bool,
        (if a && c then w x else 0) + (if a || c then w x else 0) =
        (if a then w x else 0) + (if c then w x else 0) := by
      intro a c
      cases a <;> cases c <;> simp
    specialize point (b x) (d x)
    rw [Nat.add_add_add_comm,point,ih,Nat.add_add_add_comm]

/-- Both lattice operations preserve maximum total retained weight. -/
theorem weightedMergeLattice (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat) (bound : Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    let optimal := fun b a => feasible b a ∧ score b a = bound
    (∀ b a, feasible b a → score b a ≤ bound) →
    ∀ b a d c, optimal b a → optimal d c →
      optimal (fun x => b x && d x) (fun x => a x || c x) ∧
      optimal (fun x => b x || d x) (fun x => a x && c x) := by
  intro feasible w wt bound score optimal upper b a d c first second
  obtain ⟨fb,sb⟩ := first
  obtain ⟨fd,sd⟩ := second
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c fb fd
  have h1 := upper _ _ h
  have h2 := upper _ _ k
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  refine ⟨⟨h,?_⟩,⟨k,?_⟩⟩ <;> unfold score at * <;> omega

/-- For two feasible repairs, taking opposite unions and intersections
preserves the sum of their shortfalls from any common upper bound. -/
theorem mergeDeficitIdentity (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat) (bound : Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    (∀ b a, feasible b a → score b a ≤ bound) →
    ∀ b a d c, feasible b a → feasible d c →
      (bound - score (fun x => b x && d x) (fun x => a x || c x)) +
      (bound - score (fun x => b x || d x) (fun x => a x && c x)) =
      (bound - score b a) + (bound - score d c) := by
  intro feasible w wt bound score upper b a d c first second
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  have h1 := upper _ _ h
  have h2 := upper _ _ k
  have h3 := upper _ _ first
  have h4 := upper _ _ second
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  unfold score at *
  omega

theorem optimalMergeOfNearPair (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat) (bound : Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    (∀ b a, feasible b a → score b a ≤ bound) →
    ∀ b a d c, feasible b a → feasible d c →
      2 * bound ≤ score b a + score d c + 1 →
      score (fun x => b x && d x) (fun x => a x || c x) = bound ∨
      score (fun x => b x || d x) (fun x => a x && c x) = bound := by
  intro feasible w wt bound score upper b a d c first second near
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  have h1 := upper _ _ h
  have h2 := upper _ _ k
  have h3 := upper _ _ first
  have h4 := upper _ _ second
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  unfold score at *
  omega

theorem mergeRegretBound (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat) (bound : Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    (∀ b a, feasible b a → score b a ≤ bound) →
    ∀ b a d c, feasible b a → feasible d c →
      ∀ ε, 2 * bound ≤ score b a + score d c + ε →
      bound ≤ score (fun x => b x && d x) (fun x => a x || c x) + ε ∧
      bound ≤ score (fun x => b x || d x) (fun x => a x && c x) + ε := by
  intro feasible w wt bound score upper b a d c first second ε near
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  have h1 := upper _ _ h
  have h2 := upper _ _ k
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  unfold score at *
  omega

theorem mergeWithOptimum (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat) (bound : Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    (∀ b a, feasible b a → score b a ≤ bound) →
    ∀ b a d c, feasible b a → feasible d c →
      score d c = bound →
      score b a ≤ score (fun x => b x && d x) (fun x => a x || c x) ∧
      score b a ≤ score (fun x => b x || d x) (fun x => a x && c x) := by
  intro feasible w wt bound score upper b a d c first second optimal
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  have h1 := upper _ _ h
  have h2 := upper _ _ k
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  unfold score at *
  omega

theorem localOptimumIsGlobal (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat) (bound : Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a, feasible b a →
      (∀ d c, feasible d c → (∀ x, d x = true → b x = true) →
        (∀ x, a x = true → c x = true) → score d c ≤ bound) →
      (∀ d c, feasible d c → (∀ x, b x = true → d x = true) →
        (∀ x, c x = true → a x = true) → score d c ≤ bound) →
      score b a = bound → ∀ d c, feasible d c → score d c ≤ bound := by
  intro feasible w wt bound score b a first down up eq d c second
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  have h1 := down _ _ h (by intro x hx; simp only [Bool.and_eq_true] at hx; exact hx.1)
    (by intro x hx; simp [hx])
  have h2 := up _ _ k (by intro x hx; simp [hx])
    (by intro x hx; simp only [Bool.and_eq_true] at hx; exact hx.1)
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  unfold score at *
  omega

theorem directionalScoreBound (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat) (lowerSide upperSide : Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a, feasible b a →
      (∀ d c, feasible d c → (∀ x, d x = true → b x = true) →
        (∀ x, a x = true → c x = true) → score d c ≤ lowerSide) →
      (∀ d c, feasible d c → (∀ x, b x = true → d x = true) →
        (∀ x, c x = true → a x = true) → score d c ≤ upperSide) →
      ∀ d c, feasible d c → score d c + score b a ≤ lowerSide + upperSide := by
  intro feasible w wt lowerSide upperSide score b a first down up d c second
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  have h1 := down _ _ h (by intro x hx; simp only [Bool.and_eq_true] at hx; exact hx.1)
    (by intro x hx; simp [hx])
  have h2 := up _ _ k (by intro x hx; simp [hx])
    (by intro x hx; simp only [Bool.and_eq_true] at hx; exact hx.1)
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  unfold score at *
  omega

theorem directionalImprovement (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a, feasible b a →
      ∀ d c, feasible d c → ∀ gain : Nat, score b a + 2 * gain ≤ score d c + 1 →
        ∃ e f, feasible e f ∧ score b a + gain ≤ score e f ∧
          (((∀ x, e x = true → b x = true) ∧ (∀ x, a x = true → f x = true)) ∨
           ((∀ x, b x = true → e x = true) ∧ (∀ x, f x = true → a x = true))) := by
  intro feasible w wt score b a first d c second gain better
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  by_cases ok : score b a + gain ≤ score (fun x => b x && d x) (fun x => a x || c x)
  · refine ⟨_,_,h,ok,Or.inl ⟨?_,?_⟩⟩
    · intro x hx
      simp only [Bool.and_eq_true] at hx
      exact hx.1
    · intro x hx
      simp [hx]
  · refine ⟨_,_,k,?_,Or.inr ⟨?_,?_⟩⟩
    · have p := weightModular bs w b d
      have q := weightModular arrivals wt a c
      unfold score at *
      omega
    · intro x hx
      simp [hx]
    · intro x hx
      simp only [Bool.and_eq_true] at hx
      exact hx.1

theorem twoStepRepair (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    let below := fun (b a d c : List (Nat × Nat) → Bool) =>
      (∀ x, b x = true → d x = true) ∧ (∀ x, c x = true → a x = true)
    ∀ b a d c, feasible b a → feasible d c →
      ∃ e f, feasible e f ∧ score b a + score d c ≤ 2 * score e f ∧
        ((below e f b a ∧ below e f d c) ∨ (below b a e f ∧ below d c e f)) := by
  intro feasible w wt score below b a d c first second
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  by_cases ok : score b a + score d c ≤ 2 * score (fun x => b x && d x) (fun x => a x || c x)
  · refine ⟨_,_,h,ok,Or.inl ?_⟩
    unfold below
    simp only [Bool.and_eq_true,Bool.or_eq_true]
    grind
  · refine ⟨_,_,k,?_,Or.inr ?_⟩
    · have p := weightModular bs w b d
      have q := weightModular arrivals wt a c
      unfold score at *
      omega
    · unfold below
      simp only [Bool.and_eq_true,Bool.or_eq_true]
      grind

theorem monotonePathToOptimum (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    let below := fun (b a d c : List (Nat × Nat) → Bool) =>
      (∀ x, b x = true → d x = true) ∧ (∀ x, c x = true → a x = true)
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∃ e f, feasible e f ∧ score b a ≤ score e f ∧ score e f ≤ score d c ∧
        score d c - score e f ≤ (score d c - score b a) / 2 ∧
        ((below e f b a ∧ below e f d c) ∨ (below b a e f ∧ below d c e f)) := by
  intro feasible w wt score below b a d c first second optimal
  obtain ⟨e,f,mid,avg,path⟩ := twoStepRepair u v m qs seed bs arrivals old incoming
    w wt b a d c first second
  have cap := optimal e f mid
  refine ⟨e,f,mid,?_,cap,?_,path⟩ <;> dsimp at avg <;> unfold score at * <;> omega

theorem uniqueOptimumGain (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    let below := fun (b a d c : List (Nat × Nat) → Bool) =>
      (∀ x, b x = true → d x = true) ∧ (∀ x, c x = true → a x = true)
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      (∀ e f, feasible e f → score e f = score d c → below e f d c ∧ below d c e f) →
      ¬ below b a d c → ¬ below d c b a →
      score b a + 2 ≤ score d c := by
  intro feasible w wt score below b a d c first second optimal unique left right
  obtain ⟨e,f,mid,avg,path⟩ := twoStepRepair u v m qs seed bs arrivals old incoming
    w wt b a d c first second
  have cap := optimal e f mid
  have strict : score e f ≠ score d c := by
    intro eq
    have both := unique e f mid eq
    unfold below at *
    dsimp at path
    grind
  dsimp at avg
  unfold score at *
  omega

theorem incomparableDirectionalGap (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    let below := fun (b a d c : List (Nat × Nat) → Bool) =>
      (∀ x, b x = true → d x = true) ∧ (∀ x, c x = true → a x = true)
    ∀ b a d c, feasible b a → feasible d c →
      ∀ lossDown lossUp : Nat,
      (∀ e f, feasible e f → below e f d c → ¬ below d c e f →
        score e f + lossDown ≤ score d c) →
      (∀ e f, feasible e f → below d c e f → ¬ below e f d c →
        score e f + lossUp ≤ score d c) →
      ¬ below b a d c → ¬ below d c b a →
      score b a + lossDown + lossUp ≤ score d c := by
  intro feasible w wt score below b a d c first second lossDown lossUp down up left right
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  have lo := down _ _ h (by unfold below; simp only [Bool.and_eq_true,Bool.or_eq_true]; grind)
    (by unfold below at right ⊢; simp only [Bool.and_eq_true,Bool.or_eq_true]; grind)
  have hi := up _ _ k (by unfold below; simp only [Bool.and_eq_true,Bool.or_eq_true]; grind)
    (by unfold below at left ⊢; simp only [Bool.and_eq_true,Bool.or_eq_true]; grind)
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  unfold score at *
  omega

theorem supportDirectionalGap (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    let below := fun (b a d c : List (Nat × Nat) → Bool) =>
      (∀ x ∈ bs, b x = true → d x = true) ∧ (∀ x ∈ arrivals, c x = true → a x = true)
    ∀ b a d c, feasible b a → feasible d c →
      ∀ lossDown lossUp : Nat,
      (∀ e f, feasible e f → below e f d c → ¬ below d c e f →
        score e f + lossDown ≤ score d c) →
      (∀ e f, feasible e f → below d c e f → ¬ below e f d c →
        score e f + lossUp ≤ score d c) →
      ¬ below b a d c → ¬ below d c b a →
      score b a + lossDown + lossUp ≤ score d c := by
  intro feasible w wt score below b a d c first second lossDown lossUp down up left right
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  have lo := down _ _ h (by unfold below; simp only [Bool.and_eq_true,Bool.or_eq_true]; grind)
    (by unfold below at right ⊢; simp only [Bool.and_eq_true,Bool.or_eq_true]; grind)
  have hi := up _ _ k (by unfold below; simp only [Bool.and_eq_true,Bool.or_eq_true]; grind)
    (by unfold below at left ⊢; simp only [Bool.and_eq_true,Bool.or_eq_true]; grind)
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  unfold score at *
  omega

theorem supportSecondBestComparable (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    let below := fun (b a d c : List (Nat × Nat) → Bool) =>
      (∀ x ∈ bs, b x = true → d x = true) ∧ (∀ x ∈ arrivals, c x = true → a x = true)
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      (∀ e f, feasible e f → score e f = score d c → below e f d c ∧ below d c e f) →
      (∀ e f, feasible e f → score e f < score d c → score e f ≤ score b a) →
      below b a d c ∨ below d c b a := by
  intro feasible w wt score below b a d c first second optimal unique runner
  apply Classical.byContradiction
  intro neither
  obtain ⟨e,f,mid,avg,path⟩ := twoStepRepair u v m qs seed bs arrivals old incoming
    w wt b a d c first second
  have strict : score b a < score d c := by
    have cap := optimal b a first
    have ne : score b a ≠ score d c := fun h => neither (Or.inl (unique b a first h).1)
    omega
  have wins : score e f = score d c := by
    have cap := optimal e f mid
    by_cases h : score e f < score d c
    · have low := runner e f mid h
      dsimp at avg
      unfold score at *
      omega
    omega
  have both := unique e f mid wins
  unfold below at *
  dsimp at path
  grind

theorem secondBestHasComparableOptimum (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    let below := fun (b a d c : List (Nat × Nat) → Bool) =>
      (∀ x ∈ bs, b x = true → d x = true) ∧ (∀ x ∈ arrivals, c x = true → a x = true)
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      score b a < score d c →
      (∀ e f, feasible e f → score e f < score d c → score e f ≤ score b a) →
      ∃ e f, feasible e f ∧ score e f = score d c ∧
        ((below e f b a ∧ below e f d c) ∨ (below b a e f ∧ below d c e f)) := by
  intro feasible w wt score below b a d c first second optimal strict runner
  obtain ⟨e,f,mid,avg,path⟩ := twoStepRepair u v m qs seed bs arrivals old incoming
    w wt b a d c first second
  refine ⟨e,f,mid,?_,?_⟩
  · have cap := optimal e f mid
    by_cases h : score e f < score d c
    · have low := runner e f mid h
      dsimp at avg
      unfold score at *
      omega
    omega
  · unfold below
    dsimp at path
    grind

theorem secondBestMergeScores (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      score b a < score d c →
      (∀ e f, feasible e f → score e f < score d c → score e f ≤ score b a) →
      let low := score (fun x => b x && d x) (fun x => a x || c x)
      let high := score (fun x => b x || d x) (fun x => a x && c x)
      (low = score b a ∧ high = score d c) ∨ (high = score b a ∧ low = score d c) := by
  intro feasible w wt score b a d c first second optimal strict runner low high
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a d c first second
  have h1 := optimal _ _ h
  have h2 := optimal _ _ k
  have h3 := runner _ _ h
  have h4 := runner _ _ k
  have p := weightModular bs w b d
  have q := weightModular arrivals wt a c
  unfold low high
  unfold score at *
  omega

theorem twoRunnerMergeScores (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      score b a < score d c →
      (∀ e f, feasible e f → score e f < score d c → score e f ≤ score b a) →
      ∀ e f, feasible e f → score e f = score b a →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      (low = score b a ∧ high = score b a) ∨
      (low = score d c ∧ high + score d c = 2 * score b a) ∨
      (high = score d c ∧ low + score d c = 2 * score b a) := by
  intro feasible w wt score b a d c first _second optimal strict runner e f other same low high
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have h1 := optimal _ _ h
  have h2 := optimal _ _ k
  have h3 := runner _ _ h
  have h4 := runner _ _ k
  have p := weightModular bs w b e
  have q := weightModular arrivals wt a f
  unfold low high
  unfold score at *
  omega

theorem runnerClosureOfMissingScore (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      score b a < score d c →
      (∀ e f, feasible e f → score e f < score d c → score e f ≤ score b a) →
      ∀ e f, feasible e f → score e f = score b a →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      (∀ i j, feasible i j → score i j + score d c ≠ 2 * score b a) →
      low = score b a ∧ high = score b a := by
  intro feasible w wt score b a d c first second optimal strict runner e f other same low high absent
  have cases := twoRunnerMergeScores u v m qs seed bs arrivals old incoming w wt
    b a d c first second optimal strict runner e f other same
  change (low = score b a ∧ high = score b a) ∨
    (low = score d c ∧ high + score d c = 2 * score b a) ∨
    (high = score d c ∧ low + score d c = 2 * score b a) at cases
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  rcases cases with ok | ⟨_,bad⟩ | ⟨_,bad⟩
  · exact ok
  · exact False.elim (absent _ _ k bad)
  · exact False.elim (absent _ _ h bad)

theorem mergeDeficitInterval (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      (score d c - low) + (score d c - high) = budget ∧
      (∀ gap : Nat, (∀ i j, feasible i j → score i j < score d c →
        gap + score i j ≤ score d c) → budget < 2 * gap →
        low = score d c ∨ high = score d c) := by
  intro feasible w wt score b a d c first _ optimal e f other low high budget
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left : low ≤ score d c := optimal _ _ h
  have right : high ≤ score d c := optimal _ _ k
  have total : low + high = score b a + score e f := by
    have p := weightModular bs w b e
    have q := weightModular arrivals wt a f
    unfold low high score
    omega
  have x := optimal _ _ first
  have y := optimal _ _ other
  unfold budget
  constructor
  · omega
  · intro gap sep small
    by_cases l : low = score d c
    · exact Or.inl l
    by_cases r : high = score d c
    · exact Or.inr r
    have pl : gap + low ≤ score d c := sep _ _ h (Nat.lt_of_le_of_ne left l)
    have pr : gap + high ≤ score d c := sep _ _ k (Nat.lt_of_le_of_ne right r)
    omega

theorem mergeGapBoundary (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ gap : Nat, (∀ i j, feasible i j → score i j < score d c →
        gap + score i j ≤ score d c) → budget ≤ 2 * gap →
      low = score d c ∨ high = score d c ∨
        (budget = 2 * gap ∧ low + gap = score d c ∧ high + gap = score d c) := by
  intro feasible w wt score b a d c first best optimal e f other low high budget gap sep small
  have total : (score d c - low) + (score d c - high) = budget :=
    (mergeDeficitInterval u v m qs seed bs arrivals old incoming w wt
      b a d c first best optimal e f other).1
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left : low ≤ score d c := optimal _ _ h
  have right : high ≤ score d c := optimal _ _ k
  by_cases l : low = score d c
  · exact Or.inl l
  by_cases r : high = score d c
  · exact Or.inr (Or.inl r)
  have pl : gap + low ≤ score d c := sep _ _ h (Nat.lt_of_le_of_ne left l)
  have pr : gap + high ≤ score d c := sep _ _ k (Nat.lt_of_le_of_ne right r)
  omega

theorem mergeDeficitCongruence (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ i j, feasible i j → step ∣ score d c - score i j) →
        ∃ p q : Nat, score d c - low = step * p ∧ score d c - high = step * q ∧
          budget = step * (p + q) := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step grid
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  obtain ⟨p,hp⟩ := grid _ _ h
  obtain ⟨q,hq⟩ := grid _ _ k
  refine ⟨p,q,hp,hq,?_⟩
  rw [Nat.mul_add, ← hp, ← hq]
  exact (mergeDeficitInterval u v m qs seed bs arrivals old incoming w wt
    b a d c first best optimal e f other).1.symm

theorem retainedWeightDivisible {T : Type} (xs : List T) (w : T → Nat) (step : Nat)
    (grid : ∀ x ∈ xs, step ∣ w x) (keep : T → Bool) :
    step ∣ retainedWeight xs w keep := by
  induction xs with
  | nil => simp [retainedWeight]
  | cons x xs ih =>
    simp only [retainedWeight, List.map_cons, List.sum_cons]
    apply Nat.dvd_add
    · split
      · exact grid x (by simp)
      · exact Nat.dvd_zero _
    · exact ih (fun y hy => grid y (List.mem_cons_of_mem _ hy))

theorem mergeDeficitOfWeightGrid (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
        ∃ p q : Nat, score d c - low = step * p ∧ score d c - high = step * q ∧
          budget = step * (p + q) := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step hw ht
  have grid : ∀ i j, step ∣ score i j := fun i j =>
    Nat.dvd_add (retainedWeightDivisible bs w step hw i)
      (retainedWeightDivisible arrivals wt step ht j)
  exact mergeDeficitCongruence u v m qs seed bs arrivals old incoming w wt
    b a d c first best optimal e f other step
    (fun i j _ => Nat.dvd_sub (grid d c) (grid i j))

theorem mergeSingleWeightStep (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
        budget = step →
        (low = score d c ∧ high + step = score d c) ∨
        (high = score d c ∧ low + step = score d c) := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step hw ht single
  have grid : ∀ i j, step ∣ score i j := fun i j =>
    Nat.dvd_add (retainedWeightDivisible bs w step hw i)
      (retainedWeightDivisible arrivals wt step ht j)
  have sep : ∀ i j, feasible i j → score i j < score d c →
      step + score i j ≤ score d c := by
    intro i j _ lt
    have div := Nat.dvd_sub (grid d c) (grid i j)
    have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) div
    omega
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left : low ≤ score d c := optimal _ _ h
  have right : high ≤ score d c := optimal _ _ k
  have total : (score d c - low) + (score d c - high) = budget :=
    (mergeDeficitInterval u v m qs seed bs arrivals old incoming w wt
      b a d c first best optimal e f other).1
  by_cases l : low = score d c
  · omega
  have pl : step + low ≤ score d c := sep _ _ h (Nat.lt_of_le_of_ne left l)
  omega

theorem mergeTwoWeightSteps (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
        budget = 2 * step →
        (low = score d c ∧ high + 2 * step = score d c) ∨
        (high = score d c ∧ low + 2 * step = score d c) ∨
        (low + step = score d c ∧ high + step = score d c) := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step hw ht two
  have grid : ∀ i j, step ∣ score i j := fun i j =>
    Nat.dvd_add (retainedWeightDivisible bs w step hw i)
      (retainedWeightDivisible arrivals wt step ht j)
  have sep : ∀ i j, feasible i j → score i j < score d c →
      step + score i j ≤ score d c := by
    intro i j _ lt
    have div := Nat.dvd_sub (grid d c) (grid i j)
    have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) div
    omega
  have cases := mergeGapBoundary u v m qs seed bs arrivals old incoming w wt
    b a d c first best optimal e f other step sep (Nat.le_of_eq two)
  change low = score d c ∨ high = score d c ∨
    (budget = 2 * step ∧ low + step = score d c ∧ high + step = score d c) at cases
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left : low ≤ score d c := optimal _ _ h
  have right : high ≤ score d c := optimal _ _ k
  have total : (score d c - low) + (score d c - high) = budget :=
    (mergeDeficitInterval u v m qs seed bs arrivals old incoming w wt
      b a d c first best optimal e f other).1
  omega

theorem mergeWeightPartition (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
        ∀ n, 0 < step → budget = step * n →
        ∃ i, i ≤ n ∧ low + step * i = score d c ∧
          high + step * (n-i) = score d c := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step hw ht n pos eq
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left : low ≤ score d c := optimal _ _ h
  have right : high ≤ score d c := optimal _ _ k
  obtain ⟨i,j,hi,hj,sum⟩ := mergeDeficitOfWeightGrid u v m qs seed bs arrivals old incoming
    w wt b a d c first best optimal e f other step hw ht
  change score d c - low = step * i at hi
  change score d c - high = step * j at hj
  have count : n = i + j := Nat.eq_of_mul_eq_mul_left pos (eq.symm.trans sum)
  have rest : n-i = j := by omega
  exact ⟨i,by omega,by omega,by rw [rest]; omega⟩

theorem oddMergeSeparation (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
        ∀ n, 0 < step → budget = step * (2*n+1) →
          low + step ≤ high ∨ high + step ≤ low := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step hw ht n pos eq
  obtain ⟨i,_,lo,hi⟩ := mergeWeightPartition u v m qs seed bs arrivals old incoming
    w wt b a d c first best optimal e f other step hw ht (2*n+1) pos eq
  change low + step*i = score d c at lo
  change high + step*(2*n+1-i) = score d c at hi
  by_cases h : i ≤ n
  · have le := Nat.mul_le_mul_left step (show i+1 ≤ 2*n+1-i by omega)
    rw [Nat.mul_succ] at le
    exact Or.inr (by omega)
  · have le := Nat.mul_le_mul_left step (show (2*n+1-i)+1 ≤ i by omega)
    rw [Nat.mul_succ] at le
    exact Or.inl (by omega)

theorem oddMergeExactGap (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
        ∀ n, 0 < step → budget = step * (2*n+1) →
          ∃ j, j ≤ n ∧ (low + step * (2*j+1) = high ∨
            high + step * (2*j+1) = low) := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step hw ht n pos eq
  obtain ⟨i,bound,lo,hi⟩ := mergeWeightPartition u v m qs seed bs arrivals old incoming
    w wt b a d c first best optimal e f other step hw ht (2*n+1) pos eq
  change low + step*i = score d c at lo
  change high + step*(2*n+1-i) = score d c at hi
  by_cases h : i ≤ n
  · refine ⟨n-i,by omega,Or.inr ?_⟩
    have split : 2*n+1-i = i + (2*(n-i)+1) := by omega
    rw [split, Nat.mul_add] at hi
    omega
  · refine ⟨i-n-1,by omega,Or.inl ?_⟩
    have split : i = (2*n+1-i) + (2*(i-n-1)+1) := by omega
    rw [split, Nat.mul_add] at lo
    omega

theorem evenMergeExactGap (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
        ∀ n, 0 < step → budget = step * (2*n) →
          ∃ j, j ≤ n ∧ (low + step * (2*j) = high ∨
            high + step * (2*j) = low) := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step hw ht n pos eq
  obtain ⟨i,bound,lo,hi⟩ := mergeWeightPartition u v m qs seed bs arrivals old incoming
    w wt b a d c first best optimal e f other step hw ht (2*n) pos eq
  change low + step*i = score d c at lo
  change high + step*(2*n-i) = score d c at hi
  by_cases h : i ≤ n
  · refine ⟨n-i,by omega,Or.inr ?_⟩
    have split : 2*n-i = i + 2*(n-i) := by omega
    rw [split, Nat.mul_add] at hi
    omega
  · refine ⟨i-n,by omega,Or.inl ?_⟩
    have split : i = (2*n-i) + 2*(i-n) := by omega
    rw [split, Nat.mul_add] at lo
    omega

theorem mergeGapAndDeficit (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
        ∀ n, 0 < step → budget = step * n →
        ∃ cost gap, n = 2*cost + gap ∧
          max low high + step*cost = score d c ∧
          min low high + step*gap = max low high := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step hw ht n pos eq
  obtain ⟨i,bound,lo,hi⟩ := mergeWeightPartition u v m qs seed bs arrivals old incoming
    w wt b a d c first best optimal e f other step hw ht n pos eq
  change low + step*i = score d c at lo
  change high + step*(n-i) = score d c at hi
  by_cases h : i ≤ n-i
  · refine ⟨i,n-i-i,by omega,?_⟩
    have split : n-i = i + (n-i-i) := by omega
    rw [split, Nat.mul_add] at hi
    omega
  · refine ⟨n-i,i-(n-i),by omega,?_⟩
    have split : i = (n-i) + (i-(n-i)) := by omega
    rw [split, Nat.mul_add] at lo
    omega

theorem mergeOptimalityThreshold (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
        ∀ n, 0 < step → budget = step * n →
        ∀ k, (score d c ≤ max low high + step*k ↔
          min low high + step*n ≤ max low high + step*(2*k)) := by
  intro feasible w wt score b a d c first best optimal e f other low high budget step hw ht n pos eq k
  obtain ⟨cost,gap,split,top,diff⟩ := mergeGapAndDeficit u v m qs seed bs arrivals old incoming
    w wt b a d c first best optimal e f other step hw ht n pos eq
  change max low high + step*cost = score d c at top
  change min low high + step*gap = max low high at diff
  rw [split, Nat.mul_add, Nat.mul_left_comm step 2 cost, Nat.mul_left_comm step 2 k]
  omega

theorem bestMergeDeficitAndSpread (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      let budget := (score d c - score b a) + (score d c - score e f)
      2 * (score d c - max low high) + (max low high - min low high) = budget := by
  intro feasible w wt score b a d c first best optimal e f other low high budget
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left : low ≤ score d c := optimal _ _ h
  have right : high ≤ score d c := optimal _ _ k
  have total : (score d c - low) + (score d c - high) = budget :=
    (mergeDeficitInterval u v m qs seed bs arrivals old incoming w wt
      b a d c first best optimal e f other).1
  omega

theorem mergeSpreadGain {T : Type} (bs arrivals : List T)
    (w wt : T → Nat) (b a e f : T → Bool) :
    let score := fun i j => retainedWeight bs w i + retainedWeight arrivals wt j
    let low := score (fun x => b x && e x) (fun x => a x || f x)
    let high := score (fun x => b x || e x) (fun x => a x && f x)
    ∀ gain : Nat, max (score b a) (score e f) + gain ≤ max low high ↔
      max (score b a) (score e f) - min (score b a) (score e f) + 2*gain ≤
        max low high - min low high := by
  intro score low high gain
  have total : low + high = score b a + score e f := by
    have p := weightModular bs w b e
    have q := weightModular arrivals wt a f
    unfold low high score
    omega
  omega

theorem strictMergeImprovement (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      max (score b a) (score e f) < max low high ↔
        max (score b a) (score e f) - min (score b a) (score e f) <
          max low high - min low high := by
  intro feasible w wt score b a d c first best optimal e f other low high
  have idn := bestMergeDeficitAndSpread u v m qs seed bs arrivals old incoming
    w wt b a d c first best optimal e f other
  change 2 * (score d c - max low high) + (max low high - min low high) =
    (score d c - score b a) + (score d c - score e f) at idn
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left : low ≤ score d c := optimal _ _ h
  have right : high ≤ score d c := optimal _ _ k
  have x := optimal _ _ first
  have y := optimal _ _ other
  omega

theorem mergeGainByExclusiveWeights {T : Type} (bs arrivals : List T)
    (w wt : T → Nat) (b a e f : T → Bool) :
    let score := fun i j => retainedWeight bs w i + retainedWeight arrivals wt j
    let low := score (fun x => b x && e x) (fun x => a x || f x)
    let high := score (fun x => b x || e x) (fun x => a x && f x)
    let oldOnly := fun i j : T → Bool => retainedWeight bs w (fun x => i x && !(j x))
    let newOnly := fun i j : T → Bool => retainedWeight arrivals wt (fun x => i x && !(j x))
    ∀ gain, max (score b a) (score e f) + gain ≤ max low high ↔
      (oldOnly b e + gain ≤ newOnly f a ∧ oldOnly e b + gain ≤ newOnly a f) ∨
      (newOnly a f + gain ≤ oldOnly e b ∧ newOnly f a + gain ≤ oldOnly b e) := by
  intro score low high oldOnly newOnly gain
  have diff (xs : List T) (v : T → Nat) (i j : T → Bool) :
      retainedWeight xs v (fun x => i x && !(j x)) + retainedWeight xs v (fun x => i x && j x) =
        retainedWeight xs v i := by
    unfold retainedWeight
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      have part (a b : Bool) (n : Nat) :
          (if a && !b then n else 0) + (if a && b then n else 0) =
          (if a then n else 0) := by cases a <;> cases b <;> simp
      rw [Nat.add_add_add_comm, part, ih]
  have p := diff bs w b e
  have q := diff bs w e b
  have r := diff arrivals wt a f
  have t := diff arrivals wt f a
  rw [show (fun x => e x && b x) = (fun x => b x && e x) from
    funext (fun x => Bool.and_comm _ _)] at q
  rw [show (fun x => f x && a x) = (fun x => a x && f x) from
    funext (fun x => Bool.and_comm _ _)] at t
  have m := weightModular bs w b e
  have n := weightModular arrivals wt a f
  unfold low high score oldOnly newOnly
  omega

theorem exactMergeGain {T : Type} (bs arrivals : List T)
    (w wt : T → Nat) (b a e f : T → Bool) :
    let score := fun i j => retainedWeight bs w i + retainedWeight arrivals wt j
    let low := score (fun x => b x && e x) (fun x => a x || f x)
    let high := score (fun x => b x || e x) (fun x => a x && f x)
    let oldOnly := fun i j : T → Bool => retainedWeight bs w (fun x => i x && !(j x))
    let newOnly := fun i j : T → Bool => retainedWeight arrivals wt (fun x => i x && !(j x))
    max low high - max (score b a) (score e f) =
      max (min (newOnly f a - oldOnly b e) (newOnly a f - oldOnly e b))
        (min (oldOnly e b - newOnly a f) (oldOnly b e - newOnly f a)) := by
  intro score low high oldOnly newOnly
  let G := max low high - max (score b a) (score e f)
  let H := max (min (newOnly f a - oldOnly b e) (newOnly a f - oldOnly e b))
    (min (oldOnly e b - newOnly a f) (oldOnly b e - newOnly f a))
  have test : ∀ n, 0 < n → (n ≤ G ↔ n ≤ H) := by
    intro n pos
    have h : max (score b a) (score e f) + n ≤ max low high ↔
        (oldOnly b e + n ≤ newOnly f a ∧ oldOnly e b + n ≤ newOnly a f) ∨
        (newOnly a f + n ≤ oldOnly e b ∧ newOnly f a + n ≤ oldOnly b e) :=
      mergeGainByExclusiveWeights bs arrivals w wt b a e f n
    unfold G H
    omega
  change G = H
  have p := test (G+1) (by omega)
  have q := test (H+1) (by omega)
  omega

theorem optimalExclusiveBalance (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      score b a = score d c → score e f = score d c →
        oldOnly b e = newOnly f a ∧ oldOnly e b = newOnly a f := by
  intro feasible w wt score b a d c first _best optimal e f other oldOnly newOnly x y
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left := optimal _ _ h
  have right := optimal _ _ k
  have noGain : ¬ ((oldOnly b e + 1 ≤ newOnly f a ∧ oldOnly e b + 1 ≤ newOnly a f) ∨
      (newOnly a f + 1 ≤ oldOnly e b ∧ newOnly f a + 1 ≤ oldOnly b e)) := by
    intro gain
    have better : max (score b a) (score e f) + 1 ≤
        max (score (fun x => b x && e x) (fun x => a x || f x))
            (score (fun x => b x || e x) (fun x => a x && f x)) :=
      (mergeGainByExclusiveWeights bs arrivals w wt b a e f 1).mpr gain
    omega
  have balance : oldOnly b e + newOnly a f = oldOnly e b + newOnly f a := by
    have diff (xs : List (List (Nat × Nat))) (v : List (Nat × Nat) → Nat)
        (i j : List (Nat × Nat) → Bool) :
        retainedWeight xs v (fun x => i x && !(j x)) + retainedWeight xs v j =
        retainedWeight xs v (fun x => j x && !(i x)) + retainedWeight xs v i := by
      unfold retainedWeight
      induction xs with
      | nil => simp
      | cons z zs ih =>
        have part (a b : Bool) (n : Nat) :
            (if a && !b then n else 0) + (if b then n else 0) =
            (if b && !a then n else 0) + (if a then n else 0) := by
          cases a <;> cases b <;> simp
        simp only [List.map_cons,List.sum_cons]
        rw [Nat.add_add_add_comm, part (i z) (j z), ih, ← Nat.add_add_add_comm]
    have p := diff bs w b e
    have q := diff arrivals wt a f
    unfold oldOnly newOnly
    unfold score at x y
    omega
  omega

theorem exclusiveDeficitBounds (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      newOnly f a ≤ oldOnly b e + (score d c - score b a) ∧
      oldOnly b e ≤ newOnly f a + (score d c - score e f) := by
  intro feasible w wt score b a d c first _best optimal e f other oldOnly newOnly
  obtain ⟨h,k⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left := optimal _ _ h
  have right := optimal _ _ k
  have diff (xs : List (List (Nat × Nat))) (v : List (Nat × Nat) → Nat) (i j : List (Nat × Nat) → Bool) :
      retainedWeight xs v (fun x => i x && !(j x)) + retainedWeight xs v (fun x => i x && j x) =
        retainedWeight xs v i := by
    unfold retainedWeight
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      have part (a b : Bool) (n : Nat) :
          (if a && !b then n else 0) + (if a && b then n else 0) =
          (if a then n else 0) := by cases a <;> cases b <;> simp
      rw [Nat.add_add_add_comm, part, ih]
  have p := diff bs w b e
  have q := diff bs w e b
  have r := diff arrivals wt a f
  have t := diff arrivals wt f a
  rw [show (fun x => e x && b x) = (fun x => b x && e x) from
    funext (fun x => Bool.and_comm _ _)] at q
  rw [show (fun x => f x && a x) = (fun x => a x && f x) from
    funext (fun x => Bool.and_comm _ _)] at t
  have m := weightModular bs w b e
  have n := weightModular arrivals wt a f
  unfold score at left right ⊢
  unfold oldOnly newOnly
  omega

theorem exclusiveCongruentBalance (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat, step ∣ (newOnly f a - oldOnly b e) →
      step ∣ (oldOnly b e - newOnly f a) →
      score d c - score b a < step → score d c - score e f < step →
      newOnly f a = oldOnly b e := by
  intro feasible w wt score b a d c first best optimal e f other oldOnly newOnly step x y h k
  have bounds : newOnly f a ≤ oldOnly b e + (score d c - score b a) ∧
      oldOnly b e ≤ newOnly f a + (score d c - score e f) :=
    exclusiveDeficitBounds u v m qs seed bs arrivals old incoming w wt b a d c
      first best optimal e f other
  by_cases lt : oldOnly b e < newOnly f a
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) x
    omega
  by_cases gt' : newOnly f a < oldOnly b e
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt') y
    omega
  omega

theorem exclusiveLocalBalance (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat, step ∣ newOnly f a → step ∣ oldOnly b e →
      score d c - score b a < step → score d c - score e f < step →
      newOnly f a = oldOnly b e := by
  intro feasible w wt score b a d c first best optimal e f other oldOnly newOnly step x y h k
  exact exclusiveCongruentBalance u v m qs seed bs arrivals old incoming w wt b a d c
    first best optimal e f other step (Nat.dvd_sub x y) (Nat.dvd_sub y x) h k

theorem exclusiveGridBalance (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat, (∀ x ∈ bs, step ∣ w x) → (∀ x ∈ arrivals, step ∣ wt x) →
      score d c - score b a < step → score d c - score e f < step →
      newOnly f a = oldOnly b e := by
  intro feasible w wt score b a d c first best optimal e f other oldOnly newOnly step gw gt h k
  exact exclusiveLocalBalance u v m qs seed bs arrivals old incoming w wt b a d c
    first best optimal e f other step (retainedWeightDivisible arrivals wt step gt _)
      (retainedWeightDivisible bs w step gw _) h k

theorem exclusiveResidueUnique (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step r t : Nat,
      (score d c - score b a) + (score d c - score e f) < step →
      r ≤ t + (score d c - score b a) → t ≤ r + (score d c - score e f) →
      step ∣ (newOnly f a + t - (oldOnly b e + r)) →
      step ∣ (oldOnly b e + r - (newOnly f a + t)) →
      newOnly f a + t = oldOnly b e + r := by
  intro feasible w wt score b a d c first best optimal e f other oldOnly newOnly step r t width upper lower x y
  have bounds : newOnly f a ≤ oldOnly b e + (score d c - score b a) ∧
      oldOnly b e ≤ newOnly f a + (score d c - score e f) :=
    exclusiveDeficitBounds u v m qs seed bs arrivals old incoming w wt b a d c
      first best optimal e f other
  by_cases lt : oldOnly b e + r < newOnly f a + t
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) x
    omega
  by_cases gt : newOnly f a + t < oldOnly b e + r
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) y
    omega
  omega

theorem exclusiveResidueRecover (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat,
      (score d c - score b a) + (score d c - score e f) < step →
      let shift := score d c - score e f
      newOnly f a + shift = oldOnly b e +
        ((newOnly f a % step + shift + step - oldOnly b e % step) % step) := by
  intro feasible w wt score b a d c first best optimal e f other oldOnly newOnly step width shift
  have bounds : newOnly f a ≤ oldOnly b e + (score d c - score b a) ∧
      oldOnly b e ≤ newOnly f a + (score d c - score e f) :=
    exclusiveDeficitBounds u v m qs seed bs arrivals old incoming w wt b a d c
      first best optimal e f other
  have pos : 0 < step := by omega
  have small : oldOnly b e % step < step := Nat.mod_lt _ pos
  let z := newOnly f a + shift - oldOnly b e
  have hz : z < step := by unfold z shift; omega
  have eq : newOnly f a + shift = oldOnly b e + z := by unfold z shift; omega
  have core : (newOnly f a % step + shift) % step =
      (oldOnly b e % step + z) % step := by
    rw [Nat.mod_add_mod,eq, Nat.mod_add_mod]
  have cancel : (newOnly f a % step + shift + step - oldOnly b e % step) % step = z := by
    rw [show newOnly f a % step + shift + step - oldOnly b e % step =
      newOnly f a % step + shift + (step - oldOnly b e % step) by omega]
    rw [← Nat.mod_add_mod (newOnly f a % step + shift), core, Nat.mod_add_mod,
      show oldOnly b e % step + z + (step - oldOnly b e % step) = z + step by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  rw [cancel,eq]

theorem retainedPartition {T : Type} (xs : List T) (v : T → Nat) (i j : T → Bool) :
    retainedWeight xs v (fun x => i x && !(j x)) + retainedWeight xs v (fun x => i x && j x) =
      retainedWeight xs v i := by
  unfold retainedWeight
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have part (a b : Bool) (n : Nat) :
        (if a && !b then n else 0) + (if a && b then n else 0) =
        (if a then n else 0) := by cases a <;> cases b <;> simp
    rw [Nat.add_add_add_comm, part, ih]

theorem highDeficitByResidues (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat,
      (score d c - score b a) + (score d c - score e f) < step →
      let shift := score d c - score e f
      score d c - score (fun x => b x || e x) (fun x => a x && f x) =
        (newOnly f a % step + shift + step - oldOnly b e % step) % step := by
  intro feasible w wt score b a d c first best optimal e f other oldOnly newOnly step width shift
  have recovery : newOnly f a + shift = oldOnly b e +
      ((newOnly f a % step + shift + step - oldOnly b e % step) % step) :=
    exclusiveResidueRecover u v m qs seed bs arrivals old incoming w wt b a d c
      first best optimal e f other step width
  have p := retainedPartition bs w b e
  have q := retainedPartition arrivals wt f a
  rw [show (fun x => f x && a x) = (fun x => a x && f x) from
    funext (fun x => Bool.and_comm _ _)] at q
  have modular := weightModular bs w b e
  have bound := optimal e f other
  generalize (newOnly f a % step + shift + step - oldOnly b e % step) % step = r at recovery ⊢
  unfold newOnly oldOnly shift score at recovery
  unfold score at bound ⊢
  omega

theorem bestMergedDeficit (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat,
      (score d c - score b a) + (score d c - score e f) < step →
      let shift := score d c - score e f
      let r := (newOnly f a % step + shift + step - oldOnly b e % step) % step
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      score d c - max low high = min r ((score d c - score b a) + shift - r) := by
  intro feasible w wt score b a d c first best optimal e f other oldOnly newOnly step width shift r low high
  have exactHigh : score d c - high = r :=
    highDeficitByResidues u v m qs seed bs arrivals old incoming w wt b a d c
      first best optimal e f other step width
  obtain ⟨l,h⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left := optimal _ _ l
  have right := optimal _ _ h
  have p := optimal _ _ first
  have q := optimal _ _ other
  have total : low + high = score b a + score e f := by
    have oldSum := weightModular bs w b e
    have newSum := weightModular arrivals wt a f
    unfold low high score
    omega
  unfold low high shift at *
  omega

theorem strictMergeResidueCriterion (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a d c, feasible b a → feasible d c →
      (∀ e f, feasible e f → score e f ≤ score d c) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat,
      (score d c - score b a) + (score d c - score e f) < step →
      let shift := score d c - score e f
      let r := (newOnly f a % step + shift + step - oldOnly b e % step) % step
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      max (score b a) (score e f) < max low high ↔
        r < min (score d c - score b a) shift ∨ max (score d c - score b a) shift < r := by
  intro feasible w wt score b a d c first best optimal e f other oldOnly newOnly step width shift r low high
  have exactHigh : score d c - high = r :=
    highDeficitByResidues u v m qs seed bs arrivals old incoming w wt b a d c
      first best optimal e f other step width
  obtain ⟨l,h⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left := optimal _ _ l
  have right := optimal _ _ h
  have p := optimal _ _ first
  have q := optimal _ _ other
  have total : low + high = score b a + score e f := by
    have oldSum := weightModular bs w b e
    have newSum := weightModular arrivals wt a f
    unfold low high score
    omega
  unfold low high shift at *
  omega

theorem mergeScoresFromUpperBound (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a (upper : Nat), feasible b a →
      (∀ e f, feasible e f → score e f ≤ upper) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat,
      (upper - score b a) + (upper - score e f) < step →
      let shift := upper - score e f
      let r := (newOnly f a % step + shift + step - oldOnly b e % step) % step
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      high + r = upper ∧ low + ((upper - score b a) + shift - r) = upper ∧
        (high ≥ low ↔ 2*r ≤ (upper - score b a) + shift) := by
  intro feasible w wt score b a upper first optimal e f other oldOnly newOnly step width shift r low high
  obtain ⟨l,h⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left := optimal _ _ l
  have right := optimal _ _ h
  have p := optimal _ _ first
  have q := optimal _ _ other
  have total : low + high = score b a + score e f := by
    have oldSum := weightModular bs w b e
    have newSum := weightModular arrivals wt a f
    unfold low high score
    omega
  have delta : high + newOnly f a = score e f + oldOnly b e := by
    have p := retainedPartition bs w b e
    have q := retainedPartition arrivals wt f a
    rw [show (fun x => f x && a x) = (fun x => a x && f x) from
      funext (fun x => Bool.and_comm _ _)] at q
    have modular := weightModular bs w b e
    unfold high newOnly oldOnly score
    omega
  have hl : high ≤ upper := by unfold high; omega
  have ll : low ≤ upper := by unfold low; omega
  have pos : 0 < step := by omega
  have small := Nat.mod_lt (oldOnly b e) pos
  have hz : upper - high < step := by omega
  have eq : newOnly f a + shift = oldOnly b e + (upper - high) := by unfold shift; omega
  have core : (newOnly f a % step + shift) % step =
      (oldOnly b e % step + (upper - high)) % step := by
    rw [Nat.mod_add_mod,eq,Nat.mod_add_mod]
  have recov : r = upper - high := by
    unfold r
    rw [show newOnly f a % step + shift + step - oldOnly b e % step =
      newOnly f a % step + shift + (step - oldOnly b e % step) by omega]
    rw [← Nat.mod_add_mod (newOnly f a % step + shift), core, Nat.mod_add_mod,
      show oldOnly b e % step + (upper - high) + (step - oldOnly b e % step) =
        (upper - high) + step by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  unfold shift at *
  omega

theorem mergeGainFromUpperBound (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a (upper : Nat), feasible b a →
      (∀ e f, feasible e f → score e f ≤ upper) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat,
      (upper - score b a) + (upper - score e f) < step →
      let shift := upper - score e f
      let r := (newOnly f a % step + shift + step - oldOnly b e % step) % step
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      max low high - max (score b a) (score e f) =
        min (upper - score b a) shift - min r ((upper - score b a) + shift - r) := by
  intro feasible w wt score b a upper first optimal e f other oldOnly newOnly step width shift r low high
  have recovered : high + r = upper ∧ low + ((upper - score b a) + shift - r) = upper ∧
      (high ≥ low ↔ 2*r ≤ (upper - score b a) + shift) :=
    mergeScoresFromUpperBound u v m qs seed bs arrivals old incoming w wt b a upper
      first optimal e f other step width
  have p := optimal _ _ first
  have q := optimal _ _ other
  unfold shift at *
  omega

theorem optimalMergeByResidue (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a (upper : Nat), feasible b a →
      (∀ e f, feasible e f → score e f ≤ upper) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat,
      (upper - score b a) + (upper - score e f) < step →
      let shift := upper - score e f
      let r := (newOnly f a % step + shift + step - oldOnly b e % step) % step
      (∃ i j, feasible i j ∧ score i j = upper ∧
        ((i = (fun x => b x && e x) ∧ j = (fun x => a x || f x)) ∨
         (i = (fun x => b x || e x) ∧ j = (fun x => a x && f x)))) ↔
      r = 0 ∨ r = (upper - score b a) + shift := by
  intro feasible w wt score b a upper first optimal e f other oldOnly newOnly step width shift r
  let low := score (fun x => b x && e x) (fun x => a x || f x)
  let high := score (fun x => b x || e x) (fun x => a x && f x)
  have recovered : high + r = upper ∧ low + ((upper - score b a) + shift - r) = upper ∧
      (high ≥ low ↔ 2*r ≤ (upper - score b a) + shift) :=
    mergeScoresFromUpperBound u v m qs seed bs arrivals old incoming w wt b a upper
      first optimal e f other step width
  have p := optimal _ _ first
  have q := optimal _ _ other
  obtain ⟨hl,hh⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have total : low + high = score b a + score e f := by
    have h := weightModular bs w b e
    have k := weightModular arrivals wt a f
    unfold low high score
    omega
  have criterion : low = upper ∨ high = upper ↔ r = 0 ∨ r = (upper - score b a) + shift := by
    unfold shift at *
    omega
  rw [← criterion]
  constructor
  · rintro ⟨i,j,_,eq,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl eq
    · exact Or.inr eq
  · rintro (eq | eq)
    · exact ⟨_,_,hl,eq,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,hh,eq,Or.inr ⟨rfl,rfl⟩⟩

theorem mergeImprovementWindow (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a (upper : Nat), feasible b a →
      (∀ e f, feasible e f → score e f ≤ upper) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      ∀ step : Nat,
      (upper - score b a) + (upper - score e f) < step →
      let shift := upper - score e f
      let r := (newOnly f a % step + shift + step - oldOnly b e % step) % step
      ∀ gain : Nat,
        max (score b a) (score e f) + gain ≤
          max (score (fun x => b x && e x) (fun x => a x || f x))
              (score (fun x => b x || e x) (fun x => a x && f x)) ↔
        r + gain ≤ min (upper - score b a) shift ∨
          max (upper - score b a) shift + gain ≤ r := by
  intro feasible w wt score b a upper first optimal e f other oldOnly newOnly step width shift r
  let low := score (fun x => b x && e x) (fun x => a x || f x)
  let high := score (fun x => b x || e x) (fun x => a x && f x)
  have recovered : high + r = upper ∧ low + ((upper - score b a) + shift - r) = upper ∧
      (high ≥ low ↔ 2*r ≤ (upper - score b a) + shift) :=
    mergeScoresFromUpperBound u v m qs seed bs arrivals old incoming w wt b a upper
      first optimal e f other step width
  have p := optimal _ _ first
  have q := optimal _ _ other
  obtain ⟨hl,hh⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have total : low + high = score b a + score e f := by
    have h := weightModular bs w b e
    have k := weightModular arrivals wt a f
    unfold low high score
    omega
  intro gain
  change max (score b a) (score e f) + gain ≤ max low high ↔ _
  unfold shift at *
  omega

theorem mergeResidueOnSubinterval (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a (upper : Nat), feasible b a →
      (∀ e f, feasible e f → score e f ≤ upper) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      ∀ start stop step : Nat, start ≤ upper - high → upper - high ≤ stop →
      stop < start + step →
      let r := start + (newOnly f a + (upper - score e f) + step -
        ((oldOnly b e + start) % step)) % step
      high + r = upper ∧ low + ((upper - score b a) + (upper - score e f) - r) = upper := by
  intro feasible w wt score b a upper first optimal e f other oldOnly newOnly low high start stop step lo hi width r
  obtain ⟨hl,hh⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left : low ≤ upper := optimal _ _ hl
  have right : high ≤ upper := optimal _ _ hh
  have p := optimal _ _ first
  have q := optimal _ _ other
  have total : low + high = score b a + score e f := by
    have h := weightModular bs w b e
    have k := weightModular arrivals wt a f
    unfold low high score
    omega
  have delta : high + newOnly f a = score e f + oldOnly b e := by
    have part := retainedPartition bs w b e
    have arr := retainedPartition arrivals wt f a
    rw [show (fun x => f x && a x) = (fun x => a x && f x) from
      funext (fun x => Bool.and_comm _ _)] at arr
    have modular := weightModular bs w b e
    unfold high newOnly oldOnly score
    omega
  let z := upper - high - start
  have small : z < step := by unfold z; omega
  have eq : newOnly f a + (upper - score e f) = oldOnly b e + start + z := by
    unfold z
    omega
  have rem := Nat.mod_lt (oldOnly b e + start) (show 0 < step by omega)
  have recovered : r = start + z := by
    unfold r
    rw [eq,show oldOnly b e + start + z + step - (oldOnly b e + start) % step =
      oldOnly b e + start + (z + step - (oldOnly b e + start) % step) by omega,
      ← Nat.mod_add_mod (oldOnly b e + start),
      show (oldOnly b e + start) % step + (z + step - (oldOnly b e + start) % step) =
        z + step by omega,Nat.add_mod_right,Nat.mod_eq_of_lt small]
  unfold z at recovered
  omega

theorem mergeFromExchangeBounds (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a (upper : Nat), feasible b a →
      (∀ e f, feasible e f → score e f ≤ upper) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      ∀ a₀ a₁ b₀ b₁ step : Nat,
      a₀ ≤ newOnly f a → newOnly f a ≤ a₁ →
      b₀ ≤ oldOnly b e → oldOnly b e ≤ b₁ →
      let start := (upper - score e f) + a₀ - b₁
      let stop := min ((upper - score b a) + (upper - score e f))
        ((upper - score e f) + a₁ - b₀)
      stop < start + step →
      let r := start + (newOnly f a + (upper - score e f) + step -
        ((oldOnly b e + start) % step)) % step
      high + r = upper ∧ low + ((upper - score b a) + (upper - score e f) - r) = upper := by
  intro feasible w wt score b a upper first optimal e f other oldOnly newOnly low high
    a₀ a₁ b₀ b₁ step al ah bl bh start stop width r
  obtain ⟨hl,hh⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have left : low ≤ upper := optimal _ _ hl
  have right : high ≤ upper := optimal _ _ hh
  have p := optimal _ _ first
  have q := optimal _ _ other
  have total : low + high = score b a + score e f := by
    have h := weightModular bs w b e
    have k := weightModular arrivals wt a f
    unfold low high score
    omega
  have delta : high + newOnly f a = score e f + oldOnly b e := by
    have part := retainedPartition bs w b e
    have arr := retainedPartition arrivals wt f a
    rw [show (fun x => f x && a x) = (fun x => a x && f x) from
      funext (fun x => Bool.and_comm _ _)] at arr
    have modular := weightModular bs w b e
    unfold high newOnly oldOnly score
    omega
  have lo : start ≤ upper - high := by unfold start; omega
  have hi : upper - high ≤ stop := by unfold stop; omega
  exact mergeResidueOnSubinterval u v m qs seed bs arrivals old incoming w wt b a upper
    first optimal e f other start stop step lo hi width

theorem mergeFromSignedExchange (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a (upper : Nat), feasible b a →
      (∀ e f, feasible e f → score e f ≤ upper) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      ∀ left right step : Nat,
      oldOnly b e + left ≤ newOnly f a + (upper - score e f) →
      newOnly f a + (upper - score e f) ≤ oldOnly b e + right →
      right < left + step →
      let r := left + (newOnly f a + (upper - score e f) + step -
        ((oldOnly b e + left) % step)) % step
      high + r = upper ∧ low + ((upper - score b a) + (upper - score e f) - r) = upper := by
  intro feasible w wt score b a upper first optimal e f other oldOnly newOnly low high
    start stop step al ah width r
  have q := optimal _ _ other
  have cap : high ≤ upper := optimal _ _ (mergeLattice u v m qs seed bs arrivals old incoming
    b a e f first other).2
  have delta : high + newOnly f a = score e f + oldOnly b e := by
    have part := retainedPartition bs w b e
    have arr := retainedPartition arrivals wt f a
    rw [show (fun x => f x && a x) = (fun x => a x && f x) from
      funext (fun x => Bool.and_comm _ _)] at arr
    have modular := weightModular bs w b e
    unfold high newOnly oldOnly score
    omega
  have lo : start ≤ upper - high := by omega
  have hi : upper - high ≤ stop := by omega
  exact mergeResidueOnSubinterval u v m qs seed bs arrivals old incoming w wt b a upper
    first optimal e f other start stop step lo hi width

theorem mergeFromTwoExchangeBounds (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a (upper : Nat), feasible b a →
      (∀ e f, feasible e f → score e f ≤ upper) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      ∀ l₁ r₁ l₂ r₂ step : Nat,
      oldOnly b e + l₁ ≤ newOnly f a + (upper - score e f) →
      newOnly f a + (upper - score e f) ≤ oldOnly b e + r₁ →
      oldOnly e b + l₂ ≤ newOnly a f + (upper - score b a) →
      newOnly a f + (upper - score b a) ≤ oldOnly e b + r₂ →
      min r₁ r₂ < max l₁ l₂ + step →
      let r := max l₁ l₂ + (newOnly f a + (upper - score e f) + step -
        ((oldOnly b e + max l₁ l₂) % step)) % step
      high + r = upper ∧ low + ((upper - score b a) + (upper - score e f) - r) = upper := by
  intro feasible w wt score b a upper first optimal e f other oldOnly newOnly low high
    l₁ r₁ l₂ r₂ step al ah bl bh width r
  have p := optimal _ _ first
  have q := optimal _ _ other
  have cap : high ≤ upper := optimal _ _ (mergeLattice u v m qs seed bs arrivals old incoming
    b a e f first other).2
  have delta : high + newOnly f a = score e f + oldOnly b e := by
    have part := retainedPartition bs w b e
    have arr := retainedPartition arrivals wt f a
    rw [show (fun x => f x && a x) = (fun x => a x && f x) from
      funext (fun x => Bool.and_comm _ _)] at arr
    have modular := weightModular bs w b e
    unfold high newOnly oldOnly score
    omega
  have reverseDelta : high + newOnly a f = score b a + oldOnly e b := by
    have part := retainedPartition bs w e b
    have arr := retainedPartition arrivals wt a f
    rw [show (fun x => e x && b x) = (fun x => b x && e x) from
      funext (fun x => Bool.and_comm _ _)] at part
    have modular := weightModular bs w b e
    unfold high newOnly oldOnly score
    omega
  have lo : max l₁ l₂ ≤ upper - high := by omega
  have hi : upper - high ≤ min r₁ r₂ := by omega
  exact mergeResidueOnSubinterval u v m qs seed bs arrivals old incoming w wt b a upper
    first optimal e f other (max l₁ l₂) (min r₁ r₂) step lo hi width

theorem mergeFromComplementaryBounds (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ b a (upper : Nat), feasible b a →
      (∀ e f, feasible e f → score e f ≤ upper) →
      ∀ e f, feasible e f →
      let oldOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight bs w (fun x => i x && !(j x))
      let newOnly := fun i j : List (Nat × Nat) → Bool =>
        retainedWeight arrivals wt (fun x => i x && !(j x))
      let low := score (fun x => b x && e x) (fun x => a x || f x)
      let high := score (fun x => b x || e x) (fun x => a x && f x)
      ∀ l r p q step : Nat,
      l ≤ upper - high → upper - high ≤ r →
      p ≤ upper - low → upper - low ≤ q →
      let total := (upper - score b a) + (upper - score e f)
      let start := max l (total - q)
      let stop := min r (total - p)
      stop < start + step →
      let d := start + (newOnly f a + (upper - score e f) + step -
        ((oldOnly b e + start) % step)) % step
      high + d = upper ∧ low + (total - d) = upper := by
  intro feasible w wt score b a upper first optimal e f other oldOnly newOnly low high
    l r p q step hl hr hp hq total start stop width d
  obtain ⟨left,right⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
  have cl : low ≤ upper := optimal _ _ left
  have ch : high ≤ upper := optimal _ _ right
  have a₁ := optimal _ _ first
  have a₂ := optimal _ _ other
  have balance : low + high = score b a + score e f := by
    have h := weightModular bs w b e
    have k := weightModular arrivals wt a f
    unfold low high score
    omega
  have sum : (upper - high) + (upper - low) = total := by unfold total; omega
  have lo : start ≤ upper - high := by unfold start; omega
  have hi : upper - high ≤ stop := by unfold stop; omega
  exact mergeResidueOnSubinterval u v m qs seed bs arrivals old incoming w wt b a upper
    first optimal e f other start stop step lo hi width

theorem mergeFamilyDeficit (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a →
      let merged := xs.foldl (fun (p : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) q =>
        ((fun x => p.1 x || q.1 x), (fun x => p.2 x && q.2 x))) (b,a)
      feasible merged.1 merged.2 ∧
        upper - score merged.1 merged.2 ≤ upper - score b a +
          (xs.map (fun p => upper - score p.1 p.2)).sum := by
  intro feasible w wt score upper optimal xs
  induction xs with
  | nil => intro _ b a ok; exact ⟨ok, Nat.le_refl _⟩
  | cons p xs ih =>
    rcases p with ⟨e,f⟩
    intro all b a first
    have other : feasible e f := all (e,f) (by simp)
    obtain ⟨left,right⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
    let high := fun x => b x || e x
    let common := fun x => a x && f x
    have bound : upper - score high common ≤ upper - score b a + (upper - score e f) := by
      have cap : score (fun x => b x && e x) (fun x => a x || f x) ≤ upper := optimal _ _ left
      have h := weightModular bs w b e
      have k := weightModular arrivals wt a f
      unfold high common score
      unfold score at cap
      omega
    obtain ⟨ok,cost⟩ := ih (fun q h => all q (List.mem_cons_of_mem _ h)) high common right
    refine ⟨ok, Nat.le_trans cost ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega

theorem mergeFamilyConservation (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a →
      let merged := xs.foldl (fun (p : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) q =>
        ((fun x => p.1 x || q.1 x), (fun x => p.2 x && q.2 x))) (b,a)
      ∀ start : Nat,
      let discarded := List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) xs
      feasible merged.1 merged.2 ∧
        upper - score merged.1 merged.2 + discarded.2 = start + (upper - score b a) +
          (xs.map (fun p => upper - score p.1 p.2)).sum := by
  intro feasible w wt score upper optimal xs
  induction xs with
  | nil => intro _ b a ok merged start discarded; exact ⟨ok,by simp [merged, discarded, Nat.add_comm]⟩
  | cons p xs ih =>
    rcases p with ⟨e,f⟩
    intro all b a first merged start discarded
    have other : feasible e f := all (e,f) (by simp)
    obtain ⟨left,right⟩ := mergeLattice u v m qs seed bs arrivals old incoming b a e f first other
    let high := fun x => b x || e x
    let common := fun x => a x && f x
    let low := score (fun x => b x && e x) (fun x => a x || f x)
    have cap : low ≤ upper := optimal _ _ left
    have cap' : score high common ≤ upper := optimal _ _ right
    have h₁ := optimal _ _ first
    have h₂ := optimal _ _ other
    have balance : score high common + low = score b a + score e f := by
      have h := weightModular bs w b e
      have k := weightModular arrivals wt a f
      unfold high common low score
      omega
    obtain ⟨ok,cost⟩ := ih (fun q h => all q (List.mem_cons_of_mem _ h)) high common right (start + (upper - low))
    refine ⟨ok, ?_⟩
    unfold merged discarded
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [cost]
    omega

theorem mergeDiscardedPerm (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      ∀ ys, xs.Perm ys → (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      discarded xs = discarded ys := by
  intro feasible w wt score upper optimal xs ys perm all b a first start discarded
  let P := (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)
  let join := fun (p q : P) =>
    ((fun x => p.1 x || q.1 x), (fun x => p.2 x && q.2 x))
  have same (l r : List P) (h : l.Perm r) (p : P) :
      l.foldl join p = r.foldl join p := by
    induction h generalizing p with
    | nil => rfl
    | cons _ _ ih => exact ih _
    | swap x y l =>
      have swap : join (join p y) x = join (join p x) y := by
        apply Prod.ext
        · funext z
          simp only [join, Bool.or_assoc, Bool.or_comm (y.1 z) (x.1 z)]
        · funext z
          simp only [join, Bool.and_assoc, Bool.and_comm (y.2 z) (x.2 z)]
      simp only [List.foldl_cons, swap]
    | trans _ _ ih jk => exact (ih p).trans (jk p)
  have other : ∀ p ∈ ys, feasible p.1 p.2 := fun p hp => all p (perm.mem_iff.mpr hp)
  have left := (mergeFamilyConservation u v m qs seed bs arrivals old incoming w wt
    upper optimal xs all b a first start).2
  have right := (mergeFamilyConservation u v m qs seed bs arrivals old incoming w wt
    upper optimal ys other b a first start).2
  have invariant (l r : List Nat) (h : l.Perm r) : l.sum = r.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons,ih]
    | swap x y l => simp only [List.sum_cons]; omega
    | trans _ _ ih jk => exact ih.trans jk
  have sums := invariant _ _ (perm.map (fun (p : P) => upper - score p.1 p.2))
  change upper - score (xs.foldl join (b,a)).1 (xs.foldl join (b,a)).2 + discarded xs =
    start + (upper - score b a) + (xs.map (fun p => upper - score p.1 p.2)).sum at left
  rw [same xs ys perm (b,a), sums] at left
  exact Nat.add_left_cancel (left.trans right.symm)

theorem mergeDiscardedLowerBound (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      ∀ p ∈ xs, start + (upper - score (fun x => b x && p.1 x)
        (fun x => a x || p.2 x)) ≤ discarded xs := by
  intro feasible w wt score upper optimal xs all b a first start discarded p mem
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  have perm : xs.Perm (p :: (l ++ r)) := by
    rw [eq]
    exact List.perm_middle
  have same := mergeDiscardedPerm u v m qs seed bs arrivals old incoming w wt
    upper optimal xs _ perm all b a first start
  change discarded xs = discarded (p :: (l ++ r)) at same
  rw [same]
  let P := (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)
  let step := fun (state : P × Nat) (q : P) =>
    (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
     state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
       (fun x => state.1.2 x || q.2 x)))
  have grows (ys : List P) (s : P × Nat) : s.2 ≤ (ys.foldl step s).2 := by
    induction ys generalizing s with
    | nil => exact Nat.le_refl _
    | cons q qs ih =>
      exact Nat.le_trans (Nat.le_add_right _ _) (ih (step s q))
  exact grows (l ++ r) (step ((b,a),start) p)

theorem mergeDiscardedSubfamily (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      ∀ ys zs, xs.Perm (ys ++ zs) → discarded ys ≤ discarded xs := by
  intro feasible w wt score upper optimal xs all b a first start discarded ys zs perm
  have same := mergeDiscardedPerm u v m qs seed bs arrivals old incoming w wt
    upper optimal xs _ perm all b a first start
  change discarded xs = discarded (ys ++ zs) at same
  rw [same]
  let P := (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)
  let step := fun (state : P × Nat) (q : P) =>
    (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
     state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
       (fun x => state.1.2 x || q.2 x)))
  have grows (ys : List P) (s : P × Nat) : s.2 ≤ (ys.foldl step s).2 := by
    induction ys generalizing s with
    | nil => exact Nat.le_refl _
    | cons q qs ih =>
      exact Nat.le_trans (Nat.le_add_right _ _) (ih (step s q))
  change (ys.foldl step ((b,a),start)).2 ≤ ((ys ++ zs).foldl step ((b,a),start)).2
  rw [List.foldl_append]
  exact grows zs _

theorem mergeDiscardedMarginal (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      ∀ ys p zs, xs.Perm (ys ++ p :: zs) →
      let before := ys.foldl (fun (r : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) q =>
        ((fun x => r.1 x || q.1 x), (fun x => r.2 x && q.2 x))) (b,a)
      discarded ys + (upper - score (fun x => before.1 x && p.1 x)
        (fun x => before.2 x || p.2 x)) ≤ discarded xs := by
  intro feasible w wt score upper optimal xs all b a first start discarded ys p zs perm before
  have h := mergeDiscardedSubfamily u v m qs seed bs arrivals old incoming w wt
    upper optimal xs all b a first start (ys ++ [p]) zs (by simpa using perm)
  change discarded (ys ++ [p]) ≤ discarded xs at h
  let P := (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)
  let step := fun (state : P × Nat) (q : P) =>
    (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
     state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
       (fun x => state.1.2 x || q.2 x)))
  let join := fun (r q : P) =>
    ((fun x => r.1 x || q.1 x), (fun x => r.2 x && q.2 x))
  have proj (l : List P) (state : P × Nat) :
      (l.foldl step state).1 = l.foldl join state.1 := by
    induction l generalizing state with
    | nil => rfl
    | cons q qs ih => exact ih (step state q)
  change ((ys ++ [p]).foldl step ((b,a),start)).2 ≤ discarded xs at h
  rw [List.foldl_append] at h
  let acc := ys.foldl step ((b,a),start)
  have eq : acc.1 = before := proj ys ((b,a),start)
  rw [← eq]
  exact h

theorem mergeDiscardedLast (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      ∀ ys p, xs.Perm (ys ++ [p]) →
      let before := ys.foldl (fun (r : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) q =>
        ((fun x => r.1 x || q.1 x), (fun x => r.2 x && q.2 x))) (b,a)
      discarded ys + (upper - score (fun x => before.1 x && p.1 x)
        (fun x => before.2 x || p.2 x)) = discarded xs := by
  intro feasible w wt score upper optimal xs all b a first start discarded ys p perm before
  have same := mergeDiscardedPerm u v m qs seed bs arrivals old incoming w wt
    upper optimal xs _ perm all b a first start
  change discarded xs = discarded (ys ++ [p]) at same
  rw [same]
  let P := (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)
  let step := fun (state : P × Nat) (q : P) =>
    (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
     state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
       (fun x => state.1.2 x || q.2 x)))
  let join := fun (r q : P) =>
    ((fun x => r.1 x || q.1 x), (fun x => r.2 x && q.2 x))
  have proj (l : List P) (state : P × Nat) :
      (l.foldl step state).1 = l.foldl join state.1 := by
    induction l generalizing state with
    | nil => rfl
    | cons q qs ih => exact ih (step state q)
  let acc := ys.foldl step ((b,a),start)
  have eq : acc.1 = before := proj ys ((b,a),start)
  rw [← eq]
  unfold discarded
  rw [List.foldl_append]
  rfl

theorem mergeRedundantLast (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      ∀ ys p, xs.Perm (ys ++ [p]) →
      let before := ys.foldl (fun (r : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) q =>
        ((fun x => r.1 x || q.1 x), (fun x => r.2 x && q.2 x))) (b,a)
      (∀ x, p.1 x = true → before.1 x = true) →
      (∀ x, before.2 x = true → p.2 x = true) →
      discarded xs = discarded ys + (upper - score p.1 p.2) := by
  intro feasible w wt score upper optimal xs all b a first start discarded ys p perm before h₁ h₂
  have last := mergeDiscardedLast u v m qs seed bs arrivals old incoming w wt
    upper optimal xs all b a first start ys p perm
  change discarded ys + (upper - score (fun x => before.1 x && p.1 x)
    (fun x => before.2 x || p.2 x)) = discarded xs at last
  have left : (fun x => before.1 x && p.1 x) = p.1 := by
    funext x
    cases h : p.1 x with
    | false => simp
    | true => simp [h₁ x h]
  have right : (fun x => before.2 x || p.2 x) = p.2 := by
    funext x
    cases h : before.2 x with
    | false => simp
    | true => simp [h₂ x h]
  rw [left,right] at last
  exact last.symm

theorem mergeDuplicateLast (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      ∀ ys p, xs.Perm (ys ++ [p]) →
      p ∈ ys → discarded xs = discarded ys + (upper - score p.1 p.2) := by
  intro feasible w wt score upper optimal xs all b a first start discarded ys p perm mem
  let P := (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)
  let join := fun (r q : P) =>
    ((fun x => r.1 x || q.1 x), (fun x => r.2 x && q.2 x))
  have covers (l : List P) (r : P) (x : List (Nat × Nat)) :
      (r.1 x = true → (l.foldl join r).1 x = true) ∧
      ((l.foldl join r).2 x = true → r.2 x = true) := by
    induction l generalizing r with
    | nil => exact ⟨id,id⟩
    | cons q qs ih =>
      obtain ⟨left,right⟩ := ih (join r q)
      exact ⟨fun h => left (by simp [join,h]),fun h => (Bool.and_eq_true _ _).mp (right h) |>.1⟩
  apply mergeRedundantLast u v m qs seed bs arrivals old incoming w wt
    upper optimal xs all b a first start ys p perm
  · intro x h
    obtain ⟨l,k,rfl⟩ := List.append_of_mem mem
    rw [List.foldl_append,List.foldl_cons]
    apply (covers k (join (l.foldl join (b,a)) p) x).1
    simp [join,h]
  · intro x h
    obtain ⟨l,k,rfl⟩ := List.append_of_mem mem
    rw [List.foldl_append,List.foldl_cons] at h
    have t := (covers k (join (l.foldl join (b,a)) p) x).2 h
    exact ((Bool.and_eq_true _ _).mp t).2

theorem mergeRepeatedBlock (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      ∀ ys zs, xs.Perm (ys ++ zs) → (∀ p ∈ zs, p ∈ ys) →
        discarded xs = discarded ys + (zs.map (fun p => upper - score p.1 p.2)).sum := by
  intro feasible w wt score upper optimal xs all b a first start discarded ys zs perm subset
  have same := mergeDiscardedPerm u v m qs seed bs arrivals old incoming w wt
    upper optimal xs _ perm all b a first start
  change discarded xs = discarded (ys ++ zs) at same
  rw [same]
  have ok : ∀ p ∈ ys, feasible p.1 p.2 :=
    fun p hp => all p (perm.mem_iff.mpr (List.mem_append_left _ hp))
  clear same perm
  induction zs with
  | nil => simp
  | cons p zs ih =>
    have mem := subset p (by simp)
    have tail := ih (fun q h => subset q (List.mem_cons_of_mem _ h))
    have good : ∀ q ∈ ys ++ p :: zs, feasible q.1 q.2 := by
      intro q h
      exact ok q ((List.mem_append.mp h).elim id (subset q))
    have move : (ys ++ p :: zs).Perm ((ys ++ zs) ++ [p]) := by
      rw [List.append_assoc]
      apply List.Perm.append_left
      simpa using (List.perm_middle (a := p) (l₁ := zs) (l₂ := [])).symm
    have eq := mergeDuplicateLast u v m qs seed bs arrivals old incoming w wt
      upper optimal _ good b a first start _ p move (List.mem_append_left _ mem)
    change discarded (ys ++ p :: zs) = discarded (ys ++ zs) + (upper - score p.1 p.2) at eq
    rw [eq,tail,List.map_cons,List.sum_cons]
    omega

theorem mergeSupportInvariant (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      ∀ ys, (∀ p, p ∈ xs ↔ p ∈ ys) →
        discarded xs + (ys.map (fun p => upper - score p.1 p.2)).sum =
        discarded ys + (xs.map (fun p => upper - score p.1 p.2)).sum := by
  intro feasible w wt score upper optimal xs all b a first start discarded ys same
  have ok : ∀ p ∈ xs ++ ys, feasible p.1 p.2 := by
    intro p hp
    exact all p ((List.mem_append.mp hp).elim id (same p).mpr)
  have block := mergeRepeatedBlock u v m qs seed bs arrivals old incoming w wt
    upper optimal (xs ++ ys) ok b a first start
  have l := block xs ys (List.Perm.refl _) (fun p => (same p).mpr)
  have r := block ys xs List.perm_append_comm (fun p => (same p).mp)
  exact l.symm.trans r

theorem mergeDiscardedSubset (u v : Nat → Nat) (m : Nat) (qs : List (Nat × Nat))
    (seed : realizable u v m qs) (bs arrivals : List (List (Nat × Nat)))
    (old : realizable u v m (bs.flatten ++ qs))
    (incoming : realizable u v m (arrivals.flatten ++ qs)) :
    let feasible := fun (b a : List (Nat × Nat) → Bool) =>
      realizable u v m ((arrivals.filter a).flatten ++ ((bs.filter b).flatten ++ qs))
    ∀ (w wt : List (Nat × Nat) → Nat),
    let score := fun b a => retainedWeight bs w b + retainedWeight arrivals wt a
    ∀ upper : Nat, (∀ e f, feasible e f → score e f ≤ upper) →
    ∀ xs : List ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)),
      (∀ p ∈ xs, feasible p.1 p.2) →
      ∀ b a, feasible b a → ∀ start : Nat,
      let discarded := fun zs => (List.foldl (fun (state :
          ((List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) × Nat) (q : (List (Nat × Nat) → Bool) × (List (Nat × Nat) → Bool)) =>
        (((fun x => state.1.1 x || q.1 x), (fun x => state.1.2 x && q.2 x)),
         state.2 + (upper - score (fun x => state.1.1 x && q.1 x)
           (fun x => state.1.2 x || q.2 x)))) ((b,a),start) zs).2
      ∀ ys, (∀ p ∈ ys, p ∈ xs) →
        discarded ys ≤ discarded xs + (ys.map (fun p => upper - score p.1 p.2)).sum := by
  intro feasible w wt score upper optimal xs all b a first start discarded ys subset
  have ok : ∀ p ∈ xs ++ ys, feasible p.1 p.2 :=
    fun p hp => all p ((List.mem_append.mp hp).elim id (subset p))
  have block := mergeRepeatedBlock u v m qs seed bs arrivals old incoming w wt
    upper optimal (xs ++ ys) ok b a first start xs ys (List.Perm.refl _) subset
  have sub := mergeDiscardedSubfamily u v m qs seed bs arrivals old incoming w wt
    upper optimal (xs ++ ys) ok b a first start ys xs List.perm_append_comm
  exact Nat.le_trans sub (Nat.le_of_eq block)

-- Auxiliary state may record arbitrary order-dependent costs.
theorem mergePointwiseEq {X S : Type}
    (xs ys : List ((X → Bool) × (X → Bool)))
    (left : ∀ x, (∃ p ∈ xs, p.1 x = true) ↔ ∃ p ∈ ys, p.1 x = true)
    (right : ∀ x, (∀ p ∈ xs, p.2 x = true) ↔ ∀ p ∈ ys, p.2 x = true)
    (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
    (b a : X → Bool) (start finish : S) :
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    (xs.foldl step ((b,a),start)).1 = (ys.foldl step ((b,a),finish)).1 := by
  intro step
  have spec (zs : List ((X → Bool) × (X → Bool)))
      (r : ((X → Bool) × (X → Bool)) × S) (x : X) :
      ((zs.foldl step r).1.1 x = true ↔ r.1.1 x = true ∨ ∃ p ∈ zs, p.1 x = true) ∧
      ((zs.foldl step r).1.2 x = true ↔ r.1.2 x = true ∧ ∀ p ∈ zs, p.2 x = true) := by
    induction zs generalizing r with
    | nil => simp
    | cons q zs ih =>
      rw [List.foldl_cons, (ih (step r q)).1, (ih (step r q)).2]
      simp [step, or_assoc, and_assoc]
  apply Prod.ext
  · funext x
    apply Bool.eq_iff_iff.mpr
    rw [(spec xs _ x).1, (spec ys _ x).1]
    simp only [left]
  · funext x
    apply Bool.eq_iff_iff.mpr
    rw [(spec xs _ x).2, (spec ys _ x).2]
    simp only [right]

theorem mergeSupportEq {X S : Type}
    (xs ys : List ((X → Bool) × (X → Bool)))
    (same : ∀ p, p ∈ xs ↔ p ∈ ys)
    (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
    (b a : X → Bool) (start finish : S) :
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    (xs.foldl step ((b,a),start)).1 = (ys.foldl step ((b,a),finish)).1 := by
  apply mergePointwiseEq xs ys _ _ update b a start finish
  · intro x
    simp only [same]
  · intro x
    simp only [same]

-- The seed masks coordinates already fixed by union or intersection.
theorem mergeSeededEq_iff {X S : Type}
    (xs ys : List ((X → Bool) × (X → Bool)))
    (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
    (b a : X → Bool) (start finish : S) :
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    (xs.foldl step ((b,a),start)).1 = (ys.foldl step ((b,a),finish)).1 ↔
      (∀ x, (b x = true ∨ ∃ p ∈ xs, p.1 x = true) ↔ b x = true ∨ ∃ p ∈ ys, p.1 x = true) ∧
      (∀ x, (a x = true ∧ ∀ p ∈ xs, p.2 x = true) ↔ a x = true ∧ ∀ p ∈ ys, p.2 x = true) := by
  intro step
  have spec (zs : List ((X → Bool) × (X → Bool)))
      (r : ((X → Bool) × (X → Bool)) × S) (x : X) :
      ((zs.foldl step r).1.1 x = true ↔ r.1.1 x = true ∨ ∃ p ∈ zs, p.1 x = true) ∧
      ((zs.foldl step r).1.2 x = true ↔ r.1.2 x = true ∧ ∀ p ∈ zs, p.2 x = true) := by
    induction zs generalizing r with
    | nil => simp
    | cons q zs ih =>
      rw [List.foldl_cons, (ih (step r q)).1, (ih (step r q)).2]
      simp [step, or_assoc, and_assoc]
  constructor
  · intro eq
    constructor
    · intro x
      have h := (spec xs ((b,a),start) x).1
      rw [eq] at h
      exact h.symm.trans (spec ys ((b,a),finish) x).1
    · intro x
      have h := (spec xs ((b,a),start) x).2
      rw [eq] at h
      exact h.symm.trans (spec ys ((b,a),finish) x).2
  · intro h
    apply Prod.ext
    · funext x
      apply Bool.eq_iff_iff.mpr
      exact ((spec xs ((b,a),start) x).1.trans (h.1 x)).trans (spec ys ((b,a),finish) x).1.symm
    · funext x
      apply Bool.eq_iff_iff.mpr
      exact ((spec xs ((b,a),start) x).2.trans (h.2 x)).trans (spec ys ((b,a),finish) x).2.symm

theorem mergeNeutralEq_iff {X S : Type}
    (xs ys : List ((X → Bool) × (X → Bool)))
    (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
    (start finish : S) :
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    (xs.foldl step (((fun _ => false),(fun _ => true)),start)).1 = (ys.foldl step (((fun _ => false),(fun _ => true)),finish)).1 ↔
      (∀ x, (∃ p ∈ xs, p.1 x = true) ↔ ∃ p ∈ ys, p.1 x = true) ∧
      (∀ x, (∀ p ∈ xs, p.2 x = true) ↔ ∀ p ∈ ys, p.2 x = true) := by
  simpa using mergeSeededEq_iff xs ys update (fun _ => false) (fun _ => true) start finish

-- An extra choice is invisible precisely when the current union
-- covers its first component and its second covers the intersection.
theorem mergeAbsorbs_iff {X S : Type}
    (xs : List ((X → Bool) × (X → Bool)))
    (p : (X → Bool) × (X → Bool))
    (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
    (b a : X → Bool) (start finish : S) :
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    ((p :: xs).foldl step ((b,a),start)).1 = (xs.foldl step ((b,a),finish)).1 ↔
      (∀ x, p.1 x = true → b x = true ∨ ∃ q ∈ xs, q.1 x = true) ∧
      (∀ x, a x = true → (∀ q ∈ xs, q.2 x = true) → p.2 x = true) := by
  intro step
  apply (mergeSeededEq_iff (p :: xs) xs update b a start finish).trans
  simp only [List.forall_mem_cons]
  constructor
  · rintro ⟨left,right⟩
    exact ⟨fun x h => (left x).mp (.inr ⟨p,by simp,h⟩),
      fun x ha hs => ((right x).mpr ⟨ha,hs⟩).2.1⟩
  · rintro ⟨left,right⟩
    constructor
    · intro x
      constructor
      · rintro (seed | ⟨q,mem,hq⟩)
        · exact .inl seed
        rcases List.mem_cons.mp mem with rfl | tail
        · exact left x hq
        · exact .inr ⟨q,tail,hq⟩
      · rintro (seed | ⟨q,mem,hq⟩)
        · exact .inl seed
        · exact .inr ⟨q,List.mem_cons_of_mem _ mem,hq⟩
    · intro x
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,right x h.1 h.2,h.2⟩⟩

-- A whole block can be dropped exactly when each of its choices
-- is separately redundant relative to the retained family.
theorem mergeAbsorbsBlock_iff {X S : Type}
    (xs ys : List ((X → Bool) × (X → Bool)))
    (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
    (b a : X → Bool) (start finish : S) :
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    ((ys ++ xs).foldl step ((b,a),start)).1 = (xs.foldl step ((b,a),finish)).1 ↔
      ∀ p ∈ ys, ((p :: xs).foldl step ((b,a),start)).1 =
        (xs.foldl step ((b,a),finish)).1 := by
  intro step
  apply (mergeSeededEq_iff (ys ++ xs) xs update b a start finish).trans
  have single := fun p => mergeAbsorbs_iff xs p update b a start finish
  constructor
  · rintro ⟨left,right⟩ p mem
    apply (single p).mpr
    exact ⟨fun x h => (left x).mp (.inr ⟨p,List.mem_append_left _ mem,h⟩),
      fun x ha hs => ((right x).mpr ⟨ha,hs⟩).2 p (List.mem_append_left _ mem)⟩
  · intro each
    constructor
    · intro x
      constructor
      · rintro (seed | ⟨p,hp,h⟩)
        · exact .inl seed
        rcases List.mem_append.mp hp with hy | hx
        · exact ((single p).mp (each p hy)).1 x h
        · exact .inr ⟨p,hx,h⟩
      · rintro (seed | ⟨p,hp,h⟩)
        · exact .inl seed
        · exact .inr ⟨p,List.mem_append_right _ hp,h⟩
    · intro x
      constructor
      · exact fun h => ⟨h.1,fun p hp => h.2 p (List.mem_append_right _ hp)⟩
      · rintro ⟨ha,hs⟩
        refine ⟨ha,?_⟩
        intro p hp
        rcases List.mem_append.mp hp with hy | hx
        · exact ((single p).mp (each p hy)).2 x ha hs
        · exact hs p hx

-- Compress an entire block into one pair of predicates. Auxiliary
-- costs may change, but the two resulting selections are identical.
theorem mergeCompressBlock {X S : Type}
    (xs ys : List ((X → Bool) × (X → Bool)))
    (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
    (b a : X → Bool) (start finish : S) :
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    let summary := ((fun x => ys.any (fun p => p.1 x)),
                    (fun x => ys.all (fun p => p.2 x)))
    ((ys ++ xs).foldl step ((b,a),start)).1 =
      ((summary :: xs).foldl step ((b,a),finish)).1 := by
  intro step summary
  apply mergePointwiseEq (ys ++ xs) (summary :: xs) _ _ update b a start finish
  · intro x
    constructor
    · rintro ⟨p,hp,h⟩
      rcases List.mem_append.mp hp with hy | hx
      · exact ⟨summary,by simp,List.any_eq_true.mpr ⟨p,hy,h⟩⟩
      · exact ⟨p,List.mem_cons_of_mem _ hx,h⟩
    · rintro ⟨p,hp,h⟩
      rcases List.mem_cons.mp hp with rfl | hx
      · obtain ⟨q,hq,v⟩ := List.any_eq_true.mp h
        exact ⟨q,List.mem_append_left _ hq,v⟩
      · exact ⟨p,List.mem_append_right _ hx,h⟩
  · intro x
    simp only [List.forall_mem_cons,summary,List.all_eq_true]
    constructor
    · exact fun h => ⟨fun p hp => h p (List.mem_append_left _ hp),
        fun p hp => h p (List.mem_append_right _ hp)⟩
    · exact fun h p hp => (List.mem_append.mp hp).elim (h.1 p) (h.2 p)

-- Compress every block independently, including empty blocks.
theorem mergeCompressPartition {X S : Type}
    (blocks : List (List ((X → Bool) × (X → Bool))))
    (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
    (b a : X → Bool) (start finish : S) :
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    let summarize := fun (ys : List ((X → Bool) × (X → Bool))) =>
      ((fun x => ys.any (fun p => p.1 x)), (fun x => ys.all (fun p => p.2 x)))
    (blocks.flatten.foldl step ((b,a),start)).1 =
      ((blocks.map summarize).foldl step ((b,a),finish)).1 := by
  intro step summarize
  apply mergePointwiseEq _ _ _ _ update b a start finish
  · intro x
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp hp
      exact ⟨summarize ys,List.mem_map_of_mem hy,List.any_eq_true.mpr ⟨p,mem,h⟩⟩
    · rintro ⟨q,hq,h⟩
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hq
      obtain ⟨p,hp,v⟩ := List.any_eq_true.mp h
      exact ⟨p,List.mem_flatten.mpr ⟨ys,hy,hp⟩,v⟩
  · intro x
    constructor
    · intro h q hq
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hq
      exact List.all_eq_true.mpr (fun p hp => h p (List.mem_flatten.mpr ⟨ys,hy,hp⟩))
    · intro h p hp
      obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp hp
      exact List.all_eq_true.mp (h (summarize ys) (List.mem_map_of_mem hy)) p mem

-- Retain at most one witness for every coordinate where a test succeeds.
private theorem selectWitnesses {X P : Type} (xs : List P) (test : X → P → Prop)
    (coords : List X) : ∃ ys : List P, ys ⊆ xs ∧ ys.length ≤ coords.length ∧
      ∀ x ∈ coords, (∃ p ∈ xs, test x p) → ∃ p ∈ ys, test x p := by
  classical
  induction coords with
  | nil => exact ⟨[],by simp⟩
  | cons x coords ih =>
    obtain ⟨ys,sub,size,keep⟩ := ih
    by_cases hit : ∃ p ∈ xs, test x p
    · obtain ⟨p,hp,h⟩ := hit
      refine ⟨p :: ys,?_,by simpa using size,?_⟩
      · intro q hq
        exact (List.mem_cons.mp hq).elim (fun e => e.symm ▸ hp) (fun m => sub m)
      · intro z hz ok
        rcases List.mem_cons.mp hz with rfl | tail
        · exact ⟨p,by simp,h⟩
        obtain ⟨q,m,v⟩ := keep z tail ok
        exact ⟨q,List.mem_cons_of_mem _ m,v⟩
    · refine ⟨ys,sub,Nat.le.step size,?_⟩
      intro z hz ok
      rcases List.mem_cons.mp hz with rfl | tail
      · exact False.elim (hit ok)
      exact keep z tail ok

-- Use original choices, so every individual feasibility condition
-- survives. Only the selections are guaranteed to agree.
theorem mergeSmallFamily {X S : Type} (coords : List X) (cover : ∀ x, x ∈ coords)
    (xs : List ((X → Bool) × (X → Bool))) :
    ∃ ys : List ((X → Bool) × (X → Bool)), ys ⊆ xs ∧ ys.length ≤ 2*coords.length ∧
    ∀ (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
      (b a : X → Bool) (start finish : S),
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    (xs.foldl step ((b,a),start)).1 = (ys.foldl step ((b,a),finish)).1 := by
  obtain ⟨us,su,lu,hu⟩ := selectWitnesses xs (fun x p => p.1 x = true) coords
  obtain ⟨vs,sv,lv,hv⟩ := selectWitnesses xs (fun x p => p.2 x ≠ true) coords
  have sub : us ++ vs ⊆ xs := by
    intro p hp
    exact (List.mem_append.mp hp).elim (fun m => su m) (fun m => sv m)
  refine ⟨us ++ vs,sub,by rw [List.length_append]; omega,?_⟩
  intro update b a start finish step
  apply mergePointwiseEq _ _ _ _ update b a start finish
  · intro x
    constructor
    · intro h
      obtain ⟨p,m,v⟩ := hu x (cover x) h
      exact ⟨p,List.mem_append_left _ m,v⟩
    · rintro ⟨p,m,v⟩
      exact ⟨p,sub m,v⟩
  · intro x
    refine ⟨fun h p m => h p (sub m),?_⟩
    intro h p m
    apply Classical.byContradiction
    intro bad
    obtain ⟨q,mq,v⟩ := hv x (cover x) ⟨p,m,bad⟩
    exact v (h q (List.mem_append_right _ mq))

-- Keep the last occurrence of each requested witness.
private theorem orderedWitnesses {P : Type} (xs ws : List P) :
    ∃ ys : List P, ys.Sublist xs ∧ ys.Nodup ∧ ∀ p, p ∈ ys ↔ p ∈ xs ∧ p ∈ ws := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,sub,nd,mem⟩ := ih
    by_cases keep : x ∉ xs ∧ x ∈ ws
    · refine ⟨x :: ys,sub.cons_cons x,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
      · exact fun h => keep.1 ((mem x).mp h).1
      · intro p
        by_cases eq : p = x
        · subst p
          simp [keep.2]
        · simp [eq,mem]
    · refine ⟨ys,sub.cons x,nd,?_⟩
      intro p
      by_cases eq : p = x
      · subst p
        by_cases h : x ∈ xs
        · simp [mem,h]
        · have out : x ∉ ws := fun m => keep ⟨h,m⟩
          simp [mem,out]
      · simp [eq,mem]

theorem mergeSmallSublist {X S : Type} (coords : List X) (cover : ∀ x, x ∈ coords)
    (xs : List ((X → Bool) × (X → Bool))) :
    ∃ ys : List ((X → Bool) × (X → Bool)), ys.Sublist xs ∧ ys.Nodup ∧ ys.length ≤ 2*coords.length ∧
    ∀ (update : S → ((X → Bool) × (X → Bool)) → ((X → Bool) × (X → Bool)) → S)
      (b a : X → Bool) (start finish : S),
    let step := fun (r : ((X → Bool) × (X → Bool)) × S)
        (q : (X → Bool) × (X → Bool)) =>
      (((fun x => r.1.1 x || q.1 x), (fun x => r.1.2 x && q.2 x)),
        update r.2 r.1 q)
    (xs.foldl step ((b,a),start)).1 = (ys.foldl step ((b,a),finish)).1 := by
  obtain ⟨ws,sub,size,eq⟩ := mergeSmallFamily (S := S) coords cover xs
  obtain ⟨ys,order,nd,mem⟩ := orderedWitnesses xs ws
  have same : ∀ p, p ∈ ws ↔ p ∈ ys :=
    fun p => ⟨fun h => (mem p).mpr ⟨sub h,h⟩,fun h => ((mem p).mp h).2⟩
  have le := nd.length_le_of_subset (l₂ := ws) (fun {p} h => (same p).mpr h)
  refine ⟨ys,order,nd,Nat.le_trans le size,?_⟩
  intro update b a start finish
  exact (eq update b a start start).trans (mergeSupportEq ws ys same update b a start finish)

-- Only coordinates in the two input lists are observable by filter.
-- No finiteness hypothesis on the ambient type of blocks is needed.
theorem coveredFilterWitnesses {X : Type} (bs arrivals left right : List X)
    (bl : bs ⊆ left) (ar : arrivals ⊆ right)
    (xs : List ((X → Bool) × (X → Bool))) :
    ∃ ys : List ((X → Bool) × (X → Bool)), ys.Sublist xs ∧ ys.Nodup ∧
      ys.length ≤ left.length + right.length ∧ ∀ b a : X → Bool,
      bs.filter (fun x => b x || xs.any (fun p => p.1 x)) =
        bs.filter (fun x => b x || ys.any (fun p => p.1 x)) ∧
      arrivals.filter (fun x => a x && xs.all (fun p => p.2 x)) =
        arrivals.filter (fun x => a x && ys.all (fun p => p.2 x)) := by
  obtain ⟨us,su,lu,hu⟩ := selectWitnesses xs (fun x p => p.1 x = true) left
  obtain ⟨vs,sv,lv,hv⟩ := selectWitnesses xs (fun x p => p.2 x ≠ true) right
  obtain ⟨ys,order,nd,mem⟩ := orderedWitnesses xs (us ++ vs)
  have le := nd.length_le_of_subset (l₂ := us ++ vs) (fun {p} h => ((mem p).mp h).2)
  rw [List.length_append] at le
  refine ⟨ys,order,nd,by omega,?_⟩
  intro b a
  constructor
  · apply List.filter_congr
    intro x hx
    have eq : xs.any (fun p => p.1 x) = ys.any (fun p => p.1 x) := by
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true,List.any_eq_true]
      constructor
      · intro h
        obtain ⟨p,m,v⟩ := hu x (bl hx) h
        exact ⟨p,(mem p).mpr ⟨su m,List.mem_append_left _ m⟩,v⟩
      · rintro ⟨p,m,v⟩
        exact ⟨p,order.subset m,v⟩
    rw [eq]
  · apply List.filter_congr
    intro x hx
    have eq : xs.all (fun p => p.2 x) = ys.all (fun p => p.2 x) := by
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true,List.all_eq_true]
      refine ⟨fun h p m => h p (order.subset m),?_⟩
      intro h p m
      apply Classical.byContradiction
      intro bad
      obtain ⟨q,mq,v⟩ := hv x (ar hx) ⟨p,m,bad⟩
      exact v (h q ((mem q).mpr ⟨sv mq,List.mem_append_right _ mq⟩))
    rw [eq]

theorem smallFilterWitnesses {X : Type} (bs arrivals : List X)
    (xs : List ((X → Bool) × (X → Bool))) :
    ∃ ys : List ((X → Bool) × (X → Bool)), ys.Sublist xs ∧ ys.Nodup ∧
      ys.length ≤ bs.length + arrivals.length ∧ ∀ b a : X → Bool,
      bs.filter (fun x => b x || xs.any (fun p => p.1 x)) =
        bs.filter (fun x => b x || ys.any (fun p => p.1 x)) ∧
      arrivals.filter (fun x => a x && xs.all (fun p => p.2 x)) =
        arrivals.filter (fun x => a x && ys.all (fun p => p.2 x)) := by
  exact coveredFilterWitnesses bs arrivals bs arrivals (fun {_} h => h) (fun {_} h => h) xs

theorem distinctFilterWitnesses {X : Type} (bs arrivals : List X)
    (xs : List ((X → Bool) × (X → Bool))) :
    ∃ ys : List ((X → Bool) × (X → Bool)), ys.Sublist xs ∧ ys.Nodup ∧
      (∀ left right : List X, bs ⊆ left → arrivals ⊆ right →
        ys.length ≤ left.length + right.length) ∧ ∀ b a : X → Bool,
      bs.filter (fun x => b x || xs.any (fun p => p.1 x)) =
        bs.filter (fun x => b x || ys.any (fun p => p.1 x)) ∧
      arrivals.filter (fun x => a x && xs.all (fun p => p.2 x)) =
        arrivals.filter (fun x => a x && ys.all (fun p => p.2 x)) := by
  obtain ⟨l,_,nl,ml⟩ := orderedWitnesses bs bs
  obtain ⟨r,_,nr,mr⟩ := orderedWitnesses arrivals arrivals
  obtain ⟨ys,sub,nd,size,filters⟩ := coveredFilterWitnesses bs arrivals l r
    (fun {x} h => (ml x).mpr ⟨h,h⟩) (fun {x} h => (mr x).mpr ⟨h,h⟩) xs
  refine ⟨ys,sub,nd,?_,filters⟩
  intro left right bl ar
  exact Nat.le_trans size (Nat.add_le_add
    (nl.length_le_of_subset (fun {x} h => bl ((ml x).mp h).1))
    (nr.length_le_of_subset (fun {x} h => ar ((mr x).mp h).1)))

/-- Only coordinates changed by the merge need a witness. -/
theorem activeFilterWitnesses {X : Type} (bs arrivals : List X)
    (xs : List ((X → Bool) × (X → Bool))) :
    let left := bs.filter (fun x => xs.any (fun p => p.1 x))
    let right := arrivals.filter (fun x => !(xs.all (fun p => p.2 x)))
    ∃ ys : List ((X → Bool) × (X → Bool)), ys.Sublist xs ∧ ys.Nodup ∧
      (∀ l r : List X, left ⊆ l → right ⊆ r → ys.length ≤ l.length + r.length) ∧
      (∀ x ∈ bs, xs.any (fun p => p.1 x) = ys.any (fun p => p.1 x)) ∧
      (∀ x ∈ arrivals, xs.all (fun p => p.2 x) = ys.all (fun p => p.2 x)) := by
  intro left right
  obtain ⟨ys,sub,nd,size,preserve⟩ := distinctFilterWitnesses left right xs
  obtain ⟨hl,hr⟩ := preserve (fun _ => false) (fun _ => true)
  simp only [Bool.false_or, Bool.true_and] at hl hr
  refine ⟨ys,sub,nd,size,?_,?_⟩
  · intro x hx
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have m : x ∈ left := List.mem_filter.mpr ⟨hx,h⟩
      have mem : x ∈ left.filter (fun y => xs.any (fun p => p.1 y)) :=
        List.mem_filter.mpr ⟨m,h⟩
      rw [hl] at mem
      exact (List.mem_filter.mp mem).2
    · intro h
      obtain ⟨p,hp,v⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨p,sub.subset hp,v⟩
  · intro x hx
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      exact List.all_eq_true.mpr fun p hp => List.all_eq_true.mp h p (sub.subset hp)
    · intro h
      apply Classical.byContradiction
      intro bad
      have m : x ∈ right := List.mem_filter.mpr ⟨hx,by simp [bad]⟩
      have mem : x ∈ right.filter (fun y => ys.all (fun p => p.2 y)) :=
        List.mem_filter.mpr ⟨m,h⟩
      rw [← hr] at mem
      exact bad (List.mem_filter.mp mem).2

/-- Any intermediate list containing the witnesses gives the same filters. -/
theorem stableFilterWitnesses {X : Type} (bs arrivals : List X)
    (xs : List ((X → Bool) × (X → Bool))) :
    let left := bs.filter (fun x => xs.any (fun p => p.1 x))
    let right := arrivals.filter (fun x => !(xs.all (fun p => p.2 x)))
    ∃ ys : List ((X → Bool) × (X → Bool)), ys.Sublist xs ∧ ys.Nodup ∧
      (∀ l r : List X, left ⊆ l → right ⊆ r → ys.length ≤ l.length + r.length) ∧
      ∀ zs : List ((X → Bool) × (X → Bool)), ys ⊆ zs → zs ⊆ xs → ∀ b a : X → Bool,
        bs.filter (fun x => b x || xs.any (fun p => p.1 x)) =
          bs.filter (fun x => b x || zs.any (fun p => p.1 x)) ∧
        arrivals.filter (fun x => a x && xs.all (fun p => p.2 x)) =
          arrivals.filter (fun x => a x && zs.all (fun p => p.2 x)) := by
  intro left right
  obtain ⟨ys,sub,nd,size,hl,hr⟩ := activeFilterWitnesses bs arrivals xs
  refine ⟨ys,sub,nd,size,?_⟩
  intro zs yz zx b a
  constructor
  · apply List.filter_congr
    intro x hx
    have eq : xs.any (fun p => p.1 x) = zs.any (fun p => p.1 x) := by
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h
        obtain ⟨p,m,v⟩ := List.any_eq_true.mp (show ys.any (fun p => p.1 x) = true by rw [← hl x hx]; exact h)
        exact List.any_eq_true.mpr ⟨p,yz m,v⟩
      · intro h
        obtain ⟨p,m,v⟩ := List.any_eq_true.mp h
        exact List.any_eq_true.mpr ⟨p,zx m,v⟩
    rw [eq]
  · apply List.filter_congr
    intro x hx
    have eq : xs.all (fun p => p.2 x) = zs.all (fun p => p.2 x) := by
      apply Bool.eq_iff_iff.mpr
      constructor
      · exact fun h => List.all_eq_true.mpr fun p m => List.all_eq_true.mp h p (zx m)
      · intro h
        rw [hr x hx]
        exact List.all_eq_true.mpr fun p m => List.all_eq_true.mp h p (yz m)
    rw [eq]

/-- For fixed initial filters only actual changes require witnesses. -/
theorem fixedFilterWitnesses {X : Type} (bs arrivals : List X) (b a : X → Bool)
    (xs : List ((X → Bool) × (X → Bool))) :
    let left := (bs.filter (fun x => !b x)).filter (fun x => xs.any (fun p => p.1 x))
    let right := (arrivals.filter a).filter (fun x => !(xs.all (fun p => p.2 x)))
    ∃ ys : List ((X → Bool) × (X → Bool)), ys.Sublist xs ∧ ys.Nodup ∧
      (∀ l r : List X, left ⊆ l → right ⊆ r → ys.length ≤ l.length + r.length) ∧
      ∀ zs : List ((X → Bool) × (X → Bool)), ys ⊆ zs → zs ⊆ xs →
        bs.filter (fun x => b x || xs.any (fun p => p.1 x)) =
          bs.filter (fun x => b x || zs.any (fun p => p.1 x)) ∧
        arrivals.filter (fun x => a x && xs.all (fun p => p.2 x)) =
          arrivals.filter (fun x => a x && zs.all (fun p => p.2 x)) := by
  intro left right
  obtain ⟨ys,sub,nd,size,hl,hr⟩ :=
    activeFilterWitnesses (bs.filter (fun x => !b x)) (arrivals.filter a) xs
  refine ⟨ys,sub,nd,size,?_⟩
  intro zs yz zx
  constructor
  · apply List.filter_congr
    intro x hx
    cases h : b x with
    | true => simp
    | false =>
      simp only [Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      constructor
      · rw [hl x (List.mem_filter.mpr ⟨hx,by simp [h]⟩)]
        intro hit
        obtain ⟨p,m,v⟩ := List.any_eq_true.mp hit
        exact List.any_eq_true.mpr ⟨p,yz m,v⟩
      · intro hit
        obtain ⟨p,m,v⟩ := List.any_eq_true.mp hit
        exact List.any_eq_true.mpr ⟨p,zx m,v⟩
  · apply List.filter_congr
    intro x hx
    cases h : a x with
    | false => simp
    | true =>
      simp only [Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      constructor
      · exact fun hit => List.all_eq_true.mpr fun p m => List.all_eq_true.mp hit p (zx m)
      · rw [hr x (List.mem_filter.mpr ⟨hx,h⟩)]
        exact fun hit => List.all_eq_true.mpr fun p m => List.all_eq_true.mp hit p (yz m)

theorem filterWitnessesByChange {X : Type} (bs arrivals : List X) (b a : X → Bool)
    (xs : List ((X → Bool) × (X → Bool))) :
    let added := (bs.filter (fun x => b x || xs.any (fun p => p.1 x))).length -
      (bs.filter b).length
    let removed := (arrivals.filter a).length -
      (arrivals.filter (fun x => a x && xs.all (fun p => p.2 x))).length
    ∃ ys : List ((X → Bool) × (X → Bool)), ys.Sublist xs ∧ ys.Nodup ∧
      ys.length ≤ added + removed ∧
      ∀ zs : List ((X → Bool) × (X → Bool)), ys ⊆ zs → zs ⊆ xs →
        bs.filter (fun x => b x || xs.any (fun p => p.1 x)) =
          bs.filter (fun x => b x || zs.any (fun p => p.1 x)) ∧
        arrivals.filter (fun x => a x && xs.all (fun p => p.2 x)) =
          arrivals.filter (fun x => a x && zs.all (fun p => p.2 x)) := by
  intro added removed
  obtain ⟨ys,sub,nd,size,stable⟩ := fixedFilterWitnesses bs arrivals b a xs
  refine ⟨ys,sub,nd,?_,stable⟩
  let hit := fun x => xs.any (fun p => p.1 x)
  let keep := fun x => xs.all (fun p => p.2 x)
  have plus (l : List X) :
      (l.filter (fun x => b x || hit x)).length = (l.filter b).length +
        ((l.filter (fun x => !b x)).filter hit).length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      cases hb : b x <;> cases hh : hit x <;>
        simp only [List.filter_cons,hb,hh,Bool.not_true,Bool.not_false,Bool.true_or,Bool.false_or,
          ite_true,Bool.false_eq_true,ite_false,List.length_cons] <;> omega
  have minus (l : List X) :
      (l.filter a).length = (l.filter (fun x => a x && keep x)).length +
        ((l.filter a).filter (fun x => !keep x)).length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      cases ha : a x <;> cases hk : keep x <;>
        simp only [List.filter_cons,ha,hk,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,
          ite_true,Bool.false_eq_true,ite_false,List.length_cons] <;> omega
  have le := size _ _ (fun {_} h => h) (fun {_} h => h)
  have p := plus bs
  have q := minus arrivals
  unfold added removed
  unfold hit at p
  unfold keep at q
  omega

/-- To certify a threshold of changed entries, select only that many
successful tests. Repeated coordinates may share a witness. -/
theorem thresholdWitnesses {X P : Type} (coords : List X) (xs : List P)
    (test : X → P → Bool) (k : Nat)
    (enough : k ≤ (coords.filter (fun x => xs.any (test x))).length) :
    ∃ ys : List P, ys.Sublist xs ∧ ys.Nodup ∧ ys.length ≤ k ∧
      ∀ zs : List P, ys ⊆ zs → k ≤ (coords.filter (fun x => zs.any (test x))).length := by
  let chosen := (coords.filter (fun x => xs.any (test x))).take k
  have len : chosen.length = k := by simp [chosen, Nat.min_eq_left enough]
  obtain ⟨ws,sub,size,keep⟩ := selectWitnesses xs (fun x p => test x p = true) chosen
  obtain ⟨ys,order,nd,mem⟩ := orderedWitnesses xs ws
  have le := nd.length_le_of_subset (l₂ := ws) (fun {p} h => ((mem p).mp h).2)
  refine ⟨ys,order,nd,by omega,?_⟩
  intro zs incl
  have hits (x : X) (hx : x ∈ chosen) : zs.any (test x) = true := by
    have hit := (List.mem_filter.mp ((List.take_sublist k _).subset hx)).2
    obtain ⟨p,hp,v⟩ := keep x hx (List.any_eq_true.mp hit)
    exact List.any_eq_true.mpr ⟨p,incl ((mem p).mpr ⟨sub hp,hp⟩),v⟩
  have sc : chosen.Sublist coords := (List.take_sublist k _).trans List.filter_sublist
  have bound := (sc.filter (fun x => zs.any (test x))).length_le
  rw [List.filter_eq_self.mpr hits,len] at bound
  exact bound

/-- A single certificate for the combined number of additions and
removals. A witness may account for changes on both sides. -/
theorem mergeChangeThreshold {X : Type} (bs arrivals : List X) (b a : X → Bool)
    (xs : List ((X → Bool) × (X → Bool))) (k : Nat) :
    let changes := fun ps : List ((X → Bool) × (X → Bool)) =>
      ((bs.filter (fun x => !b x)).filter (fun x => ps.any (fun p => p.1 x))).length +
      ((arrivals.filter a).filter (fun x => !(ps.all (fun p => p.2 x)))).length
    k ≤ changes xs ↔
      ∃ ys : List ((X → Bool) × (X → Bool)), ys.Sublist xs ∧ ys.Nodup ∧ ys.length ≤ k ∧
        ∀ zs : List ((X → Bool) × (X → Bool)), ys ⊆ zs → k ≤ changes zs := by
  intro changes
  let l := bs.filter (fun x => !b x)
  let r := arrivals.filter a
  let coords := l.map (fun x => (true,x)) ++ r.map (fun x => (false,x))
  let test := fun (c : Bool × X) (p : (X → Bool) × (X → Bool)) =>
    if c.1 then p.1 c.2 else !p.2 c.2
  have eq (ps : List ((X → Bool) × (X → Bool))) :
      (coords.filter (fun c => ps.any (test c))).length = changes ps := by
    have neg (x : X) : ps.any (fun p => !p.2 x) = (!(ps.all (fun p => p.2 x))) := by
      induction ps with
      | nil => rfl
      | cons p ps ih => simp [ih]
    simp [coords,List.filter_append,List.filter_map,test,Function.comp_def,neg,changes,l,r]
  constructor
  · intro enough
    rw [← eq] at enough
    obtain ⟨ys,sub,nd,size,h⟩ := thresholdWitnesses coords xs test k enough
    exact ⟨ys,sub,nd,size,fun zs incl => Nat.le_trans (h zs incl) (Nat.le_of_eq (eq zs))⟩
  · rintro ⟨ys,sub,_,_,h⟩
    exact h xs sub.subset

/-- To certify additional hits beyond a fixed prefix, only the
remaining deficit needs witnesses from the suffix. -/
theorem incrementalThreshold {X P : Type} (coords : List X) (base xs : List P)
    (test : X → P → Bool) (k : Nat) :
    let hits := fun ps : List P => (coords.filter (fun x => ps.any (test x))).length
    k ≤ hits (base ++ xs) ↔
      ∃ ys : List P, ys.Sublist xs ∧ ys.Nodup ∧ ys.length ≤ k - hits base ∧
        ∀ zs : List P, ys ⊆ zs → k ≤ hits (base ++ zs) := by
  intro hits
  let unseen := coords.filter (fun x => !(base.any (test x)))
  have count (ps : List P) : hits (base ++ ps) =
      hits base + (unseen.filter (fun x => ps.any (test x))).length := by
    unfold hits unseen
    induction coords with
    | nil => simp
    | cons x l ih =>
      cases first : base.any (test x) <;> cases later : ps.any (test x) <;>
        simp only [List.filter_cons, List.any_append, first, later, Bool.not_true,
          Bool.not_false, Bool.true_or, Bool.false_or, ite_true, Bool.false_eq_true,
          ite_false, List.length_cons] at ih ⊢ <;> omega
  constructor
  · intro enough
    rw [count] at enough
    obtain ⟨ys,order,nd,size,stable⟩ :=
      thresholdWitnesses unseen xs test (k - hits base) (by omega)
    refine ⟨ys,order,nd,size,?_⟩
    intro zs incl
    rw [count]
    have := stable zs incl
    omega
  · rintro ⟨ys,order,_,_,stable⟩
    exact stable xs order.subset

end ExteriorHall
