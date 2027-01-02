import Init

namespace Hadamard.QuotientRuns

-- A Bernoulli bound for the determinant ratio.
theorem powerBound (x : Int) (hx : 1 ≤ x) (k : Nat) :
    (x - (k : Int)) * x^k ≤ x * (x-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Int.mul_le_mul_of_nonneg_right ih (show 0 ≤ x-1 by omega)
    have hp := Int.mul_nonneg (show 0 ≤ (k : Int) by omega)
      (show 0 ≤ x^k from Int.pow_nonneg (by omega))
    rw [Int.pow_succ, Int.pow_succ, Int.natCast_succ]
    grind

theorem ratio (q : Nat) (hq : 0 < q) :
    5 * ((q : Int)+6)^q < ((q : Int)+5)^(q+1) := by
  have h := powerBound ((q : Int)+6) (by omega) q
  rw [show (q : Int)+6-1 = q+5 by omega,
      show (q : Int)+6-q = 6 by omega] at h
  have hp : 0 < ((q : Int)+5)^q := Int.pow_pos (by omega)
  have := Int.mul_pos (show 0 < (q : Int) by omega) hp
  rw [Int.pow_succ]
  grind

-- D scales the response B/A to an integer R. U/V is A'/A.
def margin (s c D R U V delta : Int) :=
  (U-V)*(D*s-c*R)-U*c*delta

theorem difference (s c D R U V delta a b x y : Int)
    (ha : V*x = U*a) (hb : D*b = a*R) (hy : D*y = x*(R+delta)) :
    V*D*((s*x-c*y)-(s*a-c*b)) = a*margin s c D R U V delta := by
  unfold margin
  grind

theorem drift (s c D R U V delta : Int) :
    margin s c D (R+delta) U V delta =
      margin s c D R U V delta - (U-V)*c*delta := by
  unfold margin
  grind

-- A local sign change controls the entire interval, including endpoint ties.
theorem peak (f : Nat → Int) (lo p hi : Nat) (hl : lo ≤ p) (hh : p ≤ hi)
    (up : ∀ i, lo ≤ i → i < p → f i ≤ f (i+1))
    (down : ∀ i, p ≤ i → i < hi → f (i+1) ≤ f i)
    (j : Nat) (hj : lo ≤ j) (hj' : j ≤ hi) : f j ≤ f p := by
  by_cases h : j = p
  · exact h ▸ Int.le_refl _
  by_cases h' : j < p
  · exact Int.le_trans (up j hj h')
      (peak f lo p hi hl hh up down (j+1) (by omega) (by omega))
  · have step := down (j-1) (by omega) (by omega)
    rw [show j-1+1 = j by omega] at step
    exact Int.le_trans step (peak f lo p hi hl hh up down (j-1) (by omega) (by omega))
termination_by (j-p)+(p-j)
decreasing_by all_goals omega

theorem response (q k n : Int) :
    (k-(n-q*k))*q*(q+6)+(n-q*k)*(q+1)*(q+5) =
      q*(q+1)*k + 5*n := by
  grind

-- The clipped ceiling p needs only the two neighboring margin tests.
theorem crossing (f a : Nat → Int) (scale intercept step : Int)
    (lo p hi : Nat) (hl : lo ≤ p) (hh : p ≤ hi)
    (hs : 0 < scale) (ht : 0 ≤ step)
    (pos : ∀ i, lo ≤ i → i < hi → 0 < a i)
    (diff : ∀ i, lo ≤ i → i < hi →
      scale * (f (i+1) - f i) = a i * (intercept - step * (i : Int)))
    (left : lo < p → step * ((p : Int)-1) ≤ intercept)
    (right : p < hi → intercept ≤ step * (p : Int))
    (j : Nat) (hj : lo ≤ j) (hj' : j ≤ hi) : f j ≤ f p := by
  apply peak f lo p hi hl hh _ _ j hj hj'
  · intro i h1 h2
    have h := Int.mul_le_mul_of_nonneg_left
      (show (i : Int) ≤ (p : Int)-1 by omega) ht
    have := left (by omega)
    have m := Int.mul_nonneg (Int.le_of_lt (pos i h1 (by omega)))
      (show 0 ≤ intercept - step * (i : Int) by omega)
    rw [← diff i h1 (by omega)] at m
    apply Classical.byContradiction
    intro bad
    have := Int.mul_neg_of_pos_of_neg hs (show f (i+1) - f i < 0 by omega)
    omega
  · intro i h1 h2
    have h := Int.mul_le_mul_of_nonneg_left
      (show (p : Int) ≤ (i : Int) by omega) ht
    have := right (by omega)
    have m := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (pos i (by omega) h2))
      (show intercept - step * (i : Int) ≤ 0 by omega)
    rw [← diff i (by omega) h2] at m
    apply Classical.byContradiction
    intro bad
    have := Int.mul_pos hs (show 0 < f (i+1) - f i by omega)
    omega

end Hadamard.QuotientRuns
