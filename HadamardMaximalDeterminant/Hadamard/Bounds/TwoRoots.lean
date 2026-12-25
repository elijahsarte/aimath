import Init

namespace Hadamard.TwoRoots

-- Symmetric border with rows (a,c,x), (c,b,y), (x,y,t).
def minor (a b c : Int) := a*b-c*c

def score (a b c x y t : Int) :=
  t*minor a b c - b*x*x - a*y*y + 2*c*x*y

theorem eliminate (a b c x y t : Int) :
    a*score a b c x y t =
      minor a b c * (a*t-x*x) - (a*y-c*x)^2 := by
  unfold score minor
  grind

theorem swap (a b c x y t : Int) :
    score a b c x y t = score b a c y x t := by
  unfold score minor
  grind

-- A left pendant subtracts u times the outer product of (1,0,1).
def cost (a b c x y t : Int) := b*(a+t-2*x)-(c-y)^2

theorem pendant (a b c x y t u : Int) :
    score (a-u) b c (x-u) y (t-u) =
      score a b c x y t - u*cost a b c x y t := by
  unfold score minor cost
  grind

theorem both (a b c x y t u v : Int) :
    score (a-u) (b-v) c (x-u) (y-v) (t-u-v) =
      score a b c x y t - u*cost a b c x y t - v*cost b a c y x t +
      u*v*(a+b+t+2*c-2*x-2*y) := by
  unfold score cost minor
  grind

theorem cost_identity (a b c x y t : Int) :
    minor a b c * cost a b c x y t =
      b*score a b c x y t + (minor a b c-b*x+c*y)^2 := by
  unfold score minor cost
  grind

private theorem square (z : Int) : 0 ≤ z^2 := by
  rw [show z^2 = z*z by grind]
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem cost_pos (a b c x y t : Int) (hb : 0 < b)
    (hm : 0 < minor a b c) (hs : 0 < score a b c x y t) :
    0 < cost a b c x y t := by
  have h := cost_identity a b c x y t
  have hp := Int.mul_pos hb hs
  have hn := square (minor a b c-b*x+c*y)
  apply Classical.byContradiction
  intro he
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) (Int.not_lt.mp he)
  omega

-- The interaction between the pendant directions is a square.
theorem correlation (a b c x y t : Int) :
    cost a b c x y t * cost b a c y x t -
      score a b c x y t * (a+b+t+2*c-2*x-2*y) =
    (a*b-c*c+c*(x+y-t)-b*x-a*y+x*y)^2 := by
  unfold cost score minor
  grind

-- After choosing left pair (u,v), the right objective is base*A - price*B.
def base (s l u v : Int) := s*u-l*v
def price (r e u v : Int) := r*u-e*v

theorem price_pos (s l r e u v : Int)
    (hs : 0 < s) (hr : 0 < r) (hv : 0 ≤ v)
    (hc : 0 ≤ l*r-s*e) (hb : 0 < base s l u v) :
    0 < price r e u v := by
  have h : s*price r e u v = r*base s l u v + (l*r-s*e)*v := by
    unfold price base
    grind
  have hp := Int.add_pos_of_pos_of_nonneg (Int.mul_pos hr hb) (Int.mul_nonneg hc hv)
  rw [← h] at hp
  apply Classical.byContradiction
  intro hn
  exact (Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos
    (Int.le_of_lt hs) (Int.not_lt.mp hn))) hp

theorem ordered (s l r e u v w z : Int)
    (hc : 0 ≤ l*r-s*e) (ho : 0 ≤ u*z-v*w) :
    base s l w z * price r e u v ≤ base s l u v * price r e w z := by
  have h := Int.mul_nonneg hc ho
  unfold base price
  grind

-- A rejected forward step stays rejected in all later rows.
theorem reject (b p d q da db : Int)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ da)
    (ho : d*p ≤ b*q) (h : b*da ≤ p*db) :
    d*da ≤ q*db := by
  have h₁ := Int.mul_le_mul_of_nonneg_right ho ha
  have h₂ := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hq)
  apply Classical.byContradiction
  intro hn
  have h₃ := Int.mul_lt_mul_of_pos_right (Int.not_le.mp hn) hp
  grind

-- On a convex chain, rejection also propagates along a single row.
theorem next_edge (b p da db dx dy : Int)
    (hp : 0 ≤ p) (ha : 0 < da) (hx : 0 ≤ dx)
    (hs : db*dx ≤ dy*da) (h : b*da ≤ p*db) :
    b*dx ≤ p*dy := by
  have h₁ := Int.mul_le_mul_of_nonneg_right h hx
  have h₂ := Int.mul_le_mul_of_nonneg_left hs hp
  apply Classical.byContradiction
  intro hn
  have h₃ := Int.mul_lt_mul_of_pos_right (Int.not_le.mp hn) ha
  grind

-- Adjacent root cliques of sizes k,m; tail determinant a, border numerator t.
theorem adjacent (k m a t : Int) :
    ((5+m)*((5-k)*a+k*t))*((5+k)*((5-m)*a+m*t)) -
      ((25+5*(k+m))*t-5*(k+m)*a)*(5*(k+m)*a+k*m*t) =
    (25*a+k*m*(a-t))^2 := by
  grind

end Hadamard.TwoRoots
