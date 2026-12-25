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

end ToggleBalance
#print axioms ToggleBalance.compress

