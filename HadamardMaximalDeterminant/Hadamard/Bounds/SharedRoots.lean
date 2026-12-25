import Init

namespace Hadamard.SharedRoots

-- q is the missing edge indicator. The identities allow arbitrary integer q.
def minor (q k m c w : Int) := 25*c+5*(k+m)*w+k*m*q*(2*w-q*c)
def base (q k m c w a f : Int) := minor q k m c w*f+(25-k*m*q^2)*w*a
def cost (q k m c w a f : Int) := (5*c+m*w)*(5*a+k*f)-k*m*q^2*c*a
def mixed (q k m c w a f : Int) := 5*(k+m)*c*a+k*m*(c*f+(w-2*q*c)*a)

-- The integer three-by-three expansion used by direct in shared_roots.py.
theorem cleared (q k m c w a f u v x y : Int) :
    let off := w-q*c
    let z := w*u-c*v
    let r := w*x-c*y
    let h := 5*c*u+k*z
    let g := 5*c*x+m*r
    let t := f*c*u*x+a*(z*x-c*y*u)
    (h*g-k*m*off*off*u*x)*t-a*(m*h*r*r*u+k*g*z*z*x-2*k*m*off*z*r*u*x) =
      c*c*u*x*((base q k m c w a f*u-cost q k m c w a f*v)*x -
        (cost q m k c w a f*u-mixed q k m c w a f*v)*y) := by
  unfold base minor cost mixed
  grind

theorem correlation (q k m c w a f : Int) :
    cost q k m c w a f * cost q m k c w a f -
      base q k m c w a f * mixed q k m c w a f =
    (25*c*a-k*m*(w-q*c)*(f-q*a))^2 := by
  unfold base minor cost mixed
  grind

theorem pivot (q k m c w : Int) (hk : 0 < k) (hm : 0 < m)
    (hc : 0 < c) (hq : 0 <= q) (hd : 0 < minor q k m c w) : 0 < 5*c+m*w := by
  by_cases h : 0 <= w
  . have := Int.mul_nonneg (Int.le_of_lt hm) h
    omega
  . have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hk) (by omega : w <= 0)
    have hqc := Int.mul_nonneg hq (Int.le_of_lt hc)
    have ht := Int.mul_nonpos_of_nonneg_of_nonpos
      (Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hk hm)) hq) (by omega : 2*w-q*c <= 0)
    have he : minor q k m c w = 5*(5*c+m*w)+5*(k*w)+k*m*q*(2*w-q*c) := by
      unfold minor
      grind
    omega

private theorem square_nonneg (z : Int) : 0 <= z^2 := by
  rw [show z^2 = z*z by grind]
  by_cases h : 0 <= z
  . exact Int.mul_nonneg h h
  . exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem cost_pos (q k m c w a f : Int) (hk : 0 < k) (hm : 0 < m)
    (hc : 0 < c) (ha : 0 < a) (hq : 0 <= q) (hd : 0 < minor q k m c w)
    (hs : 0 < base q k m c w a f) : 0 < cost q k m c w a f := by
  have he : minor q k m c w * cost q k m c w a f =
      k*(5*c+m*w)*base q k m c w a f + a*(5*(5*c+m*w)+k*m*q*(w-q*c))^2 := by
    unfold base minor cost
    grind
  have hp := Int.mul_pos (Int.mul_pos hk (pivot q k m c w hk hm hc hq hd)) hs
  have ht := Int.mul_nonneg (Int.le_of_lt ha)
    (square_nonneg (5*(5*c+m*w)+k*m*q*(w-q*c)))
  apply Classical.byContradiction
  intro h
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd) (Int.not_lt.mp h)
  omega

end Hadamard.SharedRoots

namespace Hadamard.SharedRoots

-- P,Q describe the petals, A,B the other shared cliques.
-- H is the hub contrast factor 5^(h-1).
theorem join_hub (h H P Q A B : Int) :
    let c := H*(5+h)*P*A
    let d := H*((5+h)*Q+h*P)*A + H*(5+h)*P*B
    let loss := h*H*Q
    let flower := H*(5*P+h*(P-Q))
    let response := H*(h*P+(5-h)*Q)
    flower*A = c-loss*A ∧
    response*A+flower*B = d-loss*(2*A+B) ∧
    flower*A-(response*A+flower*B) = c-d+loss*(A+B) := by
  dsimp
  constructor
  · grind
  constructor <;> grind

def score (q k m a f u v x y c w : Int) :=
  (base q k m c w a f*u-cost q k m c w a f*v)*x -
  (cost q m k c w a f*u-mixed q k m c w a f*v)*y

-- The sign of the gain is independent of the petals and hub size.
theorem join_gain (q k m a f u v x y c w A B loss : Int) :
    let F := score q k m a f u v x y
    F (c-loss*A) (w+loss*(A+B)) - F c w = loss * F (-A) (A+B) := by
  dsimp [score, base, minor, cost, mixed]
  grind

theorem join_improves (q k m a f u v x y c w A B loss : Int)
    (hl : 0 < loss) :
    let F := score q k m a f u v x y
    F c w < F (c-loss*A) (w+loss*(A+B)) ↔ 0 < F (-A) (A+B) := by
  have he := join_gain q k m a f u v x y c w A B loss
  dsimp only at he ⊢
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hl) (Int.not_lt.mp hn)
    omega
  · intro h
    have := Int.mul_pos hl h
    omega

end Hadamard.SharedRoots
