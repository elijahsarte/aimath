import Init

namespace ToggleBalance

/-- Least sum of k entries in a balanced block of total n*q+r. -/
def low (n q r k : Int) := k*q + max 0 (r+k-n)

def high (q r k : Int) := k*q + min k r

private theorem sumBound (xs : List Int) (q : Int) :
    ((∀ x ∈ xs, x ≤ q) → xs.sum ≤ (xs.length : Int)*q) ∧
    ((∀ x ∈ xs, q ≤ x) → (xs.length : Int)*q ≤ xs.sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    constructor
    · rintro ⟨hx, ht⟩
      have := ih.1 ht
      omega
    · rintro ⟨hx, ht⟩
      have := ih.2 ht
      omega

/-- Split a sorted block at any rank. Both extreme sums move inward. -/
theorem compress (xs ys : List Int) (q r : Int)
    (ord : ∀ x ∈ xs, ∀ y ∈ ys, x ≤ y)
    (total : xs.sum + ys.sum = ((xs.length : Int)+ys.length)*q+r) :
    xs.sum ≤ low ((xs.length : Int)+ys.length) q r xs.length ∧
    high q r ys.length ≤ ys.sum := by
  unfold low high
  rw [Int.add_mul] at total
  by_cases h : ∀ x ∈ xs, x ≤ q
  · have := (sumBound xs q).1 h
    omega
  · have hy : ∀ y ∈ ys, q+1 ≤ y := by
      intro y mem
      apply Classical.byContradiction
      intro bad
      exact h fun x hx => Int.le_trans (ord x hx y mem) (by omega)
    have bound := (sumBound ys (q+1)).2 hy
    rw [Int.mul_add, Int.mul_one] at bound
    omega

/-- Any k picks include t of the r raised entries. -/
theorem picks (n q r k t : Int) (ht : 0 ≤ t) (hk : t ≤ k)
    (hr : t ≤ r) (hc : k-t ≤ n-r) :
    low n q r k ≤ k*q+t ∧ k*q+t ≤ high q r k := by
  unfold low high
  omega

/-- A lower constraint on the smallest picks forces a rounded tail cost.
    The upper constraint on the largest picks gives the dual bound. -/
theorem project (xs ys : List Int) (L U ceilL floorU : Int)
    (ord : ∀ x ∈ xs, ∀ y ∈ ys, x ≤ y)
    (hl : L ≤ xs.sum) (hu : ys.sum ≤ U)
    (cl : (xs.length : Int)*(ceilL-1) < L)
    (fu : U < (ys.length : Int)*(floorU+1)) :
    L + (ys.length : Int)*ceilL ≤ xs.sum + ys.sum ∧
    xs.sum + ys.sum ≤ U + (xs.length : Int)*floorU := by
  have lower := (sumBound ys ceilL).2 (by
    intro y hy
    apply Classical.byContradiction
    intro bad
    have := (sumBound xs (ceilL-1)).1 fun x hx =>
      Int.le_trans (ord x hx y hy) (by omega)
    omega)
  have upper := (sumBound xs floorU).1 (by
    intro x hx
    apply Classical.byContradiction
    intro bad
    have := (sumBound ys (floorU+1)).2 fun y hy =>
      Int.le_trans (by omega) (ord x hx y hy)
    omega)
  omega

/-- The two pure rows and the row with the largest three inside entries
    and all outside entries exclude every C at least three. -/
theorem balancedCap (rest top : List Int) (m C outside : Int)
    (hm : 7 ≤ m) (size : (rest.length : Int) = m-3) (triple : top.length = 3)
    (ord : ∀ x ∈ rest, ∀ y ∈ top, x ≤ y)
    (insideLower : (m-2)*C+m ≤ rest.sum + top.sum)
    (outsideLower : (m-2)*C+m ≤ outside)
    (mixed : top.sum + outside ≤ 4*m-2*C+9) : C ≤ 2 := by
  apply Classical.byContradiction
  intro bad
  have prod := Int.mul_le_mul_of_nonneg_left (by omega : 3 ≤ C)
    (by omega : 0 ≤ m-2)
  have h := (project rest top rest.sum 9 0 3 ord (by omega) (by omega)
    (by rw [size]; omega) (by rw [triple]; decide)).2
  rw [size] at h
  omega

/-- A balanced block with four twos and m-4 threes on each side.
    Here x,y count selected twos. -/
theorem attainTwo (m a d x y : Int) (hm : 7 ≤ m)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hw : a ≤ m) (hb : d ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xu : x ≤ 4) (yu : y ≤ 4)
    (xa : x ≤ a) (yd : y ≤ d) :
    let D := 3*(a+d)-x-y
    2*(a+d-2)+a+d-2*a*d ≤ D ∧
    D ≤ 2*(a+d)+4*m-2 ∧ D ≤ 4*m-2*(a-1)+a*a := by
  rw [Int.mul_assoc 2 a d]
  have cross : x+y ≤ 4+2*(a*d) := by
    by_cases h : a = 0
    · simp [h]; omega
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ a) hd
    omega
  have gap : 0 ≤ (a-2)*(a-3) := by
    by_cases h : a ≤ 2
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by omega)
  have eq : (a-2)*(a-3) = a*a-5*a+6 := by grind
  dsimp
  omega

end ToggleBalance
#print axioms ToggleBalance.compress

/-- Independent scalar comparisons still admit three. -/
theorem ToggleBalance.scalarThree (m a d : Int) (hm : 7 ≤ m)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hw : a ≤ m) (hb : d ≤ m) :
    let L := 3*(a+d-2)+a+d-2*a*d
    L ≤ 2*(a+d)+4*m-2 ∧ L ≤ 4*m-3*(a-1)+a*a := by
  have prod := Int.mul_nonneg ha hd
  have sq := Int.mul_nonneg ha ha
  have bound : 7*a+4*d ≤ 4*m+a*a+2*(a*d)+9 := by
    by_cases small : d ≤ 3
    · have gap : 0 ≤ (a-3)*(a-4) := by
        by_cases h : a ≤ 3
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        exact Int.mul_nonneg (by omega) (by omega)
      have eq : (a-3)*(a-4) = a*a-7*a+12 := by grind
      omega
    have := Int.mul_le_mul_of_nonneg_left (by omega : 4 ≤ d) ha
    omega
  dsimp
  rw [Int.mul_assoc 2 a d]
  omega

#print axioms ToggleBalance.balancedCap
#print axioms ToggleBalance.attainTwo
#print axioms ToggleBalance.scalarThree

/-- j = 25, C = 5, seven toggles per block. -/
theorem ToggleBalance.integerGap (rest top : List Int) (outside : Int)
    (size : rest.length = 3) (four : top.length = 4)
    (ord : ∀ x ∈ rest, ∀ y ∈ top, x ≤ y)
    (insideLower : 32 ≤ rest.sum + top.sum)
    (outsideLower : 32 ≤ outside)
    (mixed : top.sum + outside ≤ 51) : False := by
  have h := (project rest top rest.sum 19 0 4 ord (by omega) (by omega)
    (by rw [size]; simp; omega) (by rw [four]; decide)).2
  rw [size] at h
  omega

#print axioms ToggleBalance.integerGap
