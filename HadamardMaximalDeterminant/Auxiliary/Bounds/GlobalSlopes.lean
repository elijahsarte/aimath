import Init

namespace Hadamard.GlobalSlopes

-- x = q+5. Clear denominators in the response rate increment.
theorem increment (q x : Int) (hx : x = q+5) :
    q*(q+1)*(x-1) - (q-1)*q*(x+1) = 10*q := by
  grind

-- The lower bound on the logarithmic increment ratio at x
-- exceeds the upper bound at x+1, after cancelling a factor 10.
theorem separated (x : Int) (hx : 6 ≤ x) :
    x^3 < (x*x-1)*(x+1) := by
  have := Int.mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x-2 by omega)
  grind

-- Adding a smaller marginal ratio decreases the cumulative ratio.
theorem extend (a b u v : Int) (h : u*b < a*v) :
    u*(b+v) < (a+u)*v ∧ (a+u)*b < a*(b+v) := by
  grind

-- At consecutive edges let d,e be determinant increments and u,v
-- response numerator increments.
theorem turn (s c d e u v : Int) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h : u*e < v*d) (left : s*d-c*u ≤ 0) : s*e-c*v < 0 := by
  have h1 := Int.mul_lt_mul_of_pos_left h hc
  have h2 := Int.mul_nonpos_of_nonpos_of_nonneg left (Int.le_of_lt he)
  apply Classical.byContradiction
  intro bad
  have := Int.mul_nonneg (show 0 ≤ s*e-c*v by omega) (Int.le_of_lt hd)
  grind

def score (a b : Nat → Int) (s c : Int) (i : Nat) := s*a i-c*b i

theorem propagate (a b : Nat → Int) (s c : Int) (n : Nat) (hc : 0 < c)
    (inc : ∀ i : Nat, 1 ≤ i → i < n → a i < a (i+1))
    (conv : ∀ i : Nat, 1 ≤ i → i+2 ≤ n →
      (b (i+1)-b i)*(a (i+2)-a (i+1)) < (b (i+2)-b (i+1))*(a (i+1)-a i))
    (i : Nat) (hi : 1 ≤ i) (hn : i+2 ≤ n)
    (h : score a b s c (i+1) ≤ score a b s c i) :
    score a b s c (i+2) < score a b s c (i+1) := by
  unfold score at *
  have h1 := inc i hi (by omega)
  have h2 := inc (i+1) (by omega) (by omega)
  change a (i+1) < a (i+2) at h2
  have := turn s c _ _ _ _ hc (by omega) (by omega) (conv i hi hn) (by grind)
  grind

-- A certificate at the stopping index controls both sides of the search.
theorem optimum (f : Nat → Int) (n p : Nat) (hp : 1 ≤ p) (hn : p ≤ n)
    (step : ∀ i, 1 ≤ i → i+2 ≤ n → f (i+1) ≤ f i → f (i+2) < f (i+1))
    (left : 1 < p → f (p-1) < f p) (right : p < n → f (p+1) ≤ f p)
    (j : Nat) (hj : 1 ≤ j) (hj' : j ≤ n) :
    f j ≤ f p ∧ (f j = f p → p ≤ j ∧ j ≤ p+1) := by
  have up (i : Nat) (h : 1 ≤ i) (l : i < p) : f i < f (i+1) := by
    generalize hd : p-i = d
    induction d generalizing i with
    | zero => omega
    | succ d ih =>
      by_cases he : i+1 = p
      · rw [he, show i = p-1 by omega]
        exact left (by omega)
      have hnext := ih (i+1) (by omega) (by omega) (by omega)
      change f (i+1) < f (i+2) at hnext
      apply Classical.byContradiction
      intro bad
      have := step i h (by omega) (by omega)
      omega
  have down (i : Nat) (h : p ≤ i) (l : i < n) :
      f (i+1) ≤ f i ∧ (p < i → f (i+1) < f i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : p = i+1
      · subst p
        exact ⟨right l, by omega⟩
      have := step i (by omega) (by omega) (ih (by omega) (by omega)).1
      exact ⟨Int.le_of_lt this, fun _ => this⟩
  by_cases eq : j = p
  · subst j
    omega
  by_cases lt : j < p
  · have := up j hj lt
    have := optimum f n p hp hn step left right (j+1) (by omega) (by omega)
    omega
  · have h := down (j-1) (by omega) (by omega)
    rw [show j-1+1 = j by omega] at h
    have := optimum f n p hp hn step left right (j-1) (by omega) (by omega)
    omega
termination_by (j-p)+(p-j)
decreasing_by all_goals omega

-- For negative cost apply propagate to the negated score.
theorem endpoints (f : Nat → Int) (n : Nat)
    (step : ∀ i, 1 ≤ i → i+2 ≤ n → f i ≤ f (i+1) → f (i+1) < f (i+2))
    (j : Nat) (hj : 1 ≤ j) (hn : j ≤ n) :
    f j ≤ f 1 ∨ (f j ≤ f n ∧ (f j = f n → j = n)) := by
  have rise (i : Nat) (hi : 1 ≤ i) (hl : i < n) (h : f 1 < f i) :
      f i < f (i+1) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hpos : 1 ≤ i := by
        by_cases he : i = 0
        · subst i
          exact False.elim (Int.lt_irrefl _ h)
        omega
      apply step i hpos (by omega)
      by_cases hprev : f 1 < f i
      · exact Int.le_of_lt (ih hpos (by omega) hprev)
      omega
  by_cases he : j = n
  · subst j
    omega
  by_cases h : f j ≤ f 1
  · exact Or.inl h
  have := rise j hj (by omega) (by omega)
  have := endpoints f n step (j+1) (by omega) (by omega)
  omega
termination_by n-j

end Hadamard.GlobalSlopes
