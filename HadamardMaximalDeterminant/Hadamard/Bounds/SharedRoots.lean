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

namespace Hadamard.SharedRoots

-- Quotient pair after removing the within-clique contrasts.
def pathDet (a b c d : Int) :=
  25*(5+a+b)*(5+c+d)-b*c*(5+a)*(5+d)

def pathResponse (a b c d : Int) :=
  25*((a+b)*(5+c+d)+(c+d)*(5+a+b))-b*c*(a*(5+d)+d*(5+a)+50)

-- Specialize the ModulePath.extend recurrence to four clique blocks.
theorem path_expansion (a b c d : Int) :
    let step := fun (p : Int × Int × Int × Int × Int) (z : Int) =>
      let (h,e,r,t,w) := p
      (h*(5+z)-r*z, e*(5+z)+(h-2*t-w)*z, h*z, (h-t)*z, e*z)
    let p := step (step (step (5+a,a,a,a,0) b) c) d
    p.1 = pathDet a b c d ∧ p.2.1 = pathResponse a b c d := by
  dsimp [pathDet, pathResponse]
  constructor <;> grind

theorem path_prefix (a b c d : Int) (hab : 0 < 5+a+b)
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < pathDet a b c d) :
    0 < 25*(5+a+b)+c*(25+5*a-a*b) := by
  have he : pathDet a b c d =
      (5+d)*(25*(5+a+b)+c*(25+5*a-a*b))-5*(d*c*(5+a+b)) := by
    unfold pathDet
    grind
  have ht := Int.mul_pos (Int.mul_pos hd hc) hab
  apply Classical.byContradiction
  intro hn
  have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ 5+d) (Int.not_lt.mp hn)
  omega

-- Swapping the internal cliques has the same direction as joining a hub.
theorem path_swap (a b c d H A B : Int) :
    let C := fun i j => H*pathDet a i j d*A
    let W := fun i j => C i j-H*(pathResponse a i j d*A+pathDet a i j d*B)
    let loss := 25*H*(b-c)*(d-a)
    C c b = C b c-loss*A ∧ W c b = W b c+loss*(A+B) := by
  dsimp [pathDet, pathResponse]
  constructor <;> grind

theorem path_swap_improves (a b c d H A B q k m t f u v x y : Int)
    (hh : 0 < H) (hbc : c < b) (had : a < d) :
    let C := fun i j => H*pathDet a i j d*A
    let W := fun i j => C i j-H*(pathResponse a i j d*A+pathDet a i j d*B)
    let F := score q k m t f u v x y
    F (C b c) (W b c) < F (C c b) (W c b) ↔ 0 < F (-A) (A+B) := by
  have hl : 0 < 25*H*(b-c)*(d-a) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hh) (by omega)) (by omega)
  obtain ⟨he, hw⟩ := path_swap a b c d H A B
  dsimp only at he hw |-
  rw [hw, he]
  exact join_improves _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl

end Hadamard.SharedRoots
