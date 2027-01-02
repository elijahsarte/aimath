import Init

namespace Hadamard.PendantExchange

-- S is the residual border determinant, C its rank-one cost.
-- Omit the common positive factor 5^(a+b-2).
def split (s c a b : Int) :=
  (5+a)*(5+b)*s - (a*(5+b)+b*(5+a))*c

def joined (s c n : Int) := 5*((5+n)*s-n*c)

theorem gain (s c a b : Int) :
    split s c a b - joined s c (a+b) = a*b*(s-2*c) := by
  unfold split joined
  grind

theorem transfer (s c a b : Int) :
    split s c (a-1) (b+1) - split s c a b = (a-b-1)*(s-2*c) := by
  unfold split
  grind

-- Absorb another clique, still omitting its power of five.
def absorb (s c k : Int) := (5+k)*s-k*c
def cost (c k : Int) := (5+k)*c

theorem commute (s c a b : Int) :
    absorb (absorb s c a) (cost c a) b = split s c a b := by
  unfold absorb cost split
  grind

theorem absorb_gain (s c k : Int) :
    absorb s c k - 2*cost c k = (5+k)*(s-2*c)-k*c := by
  unfold absorb cost
  grind

-- At a maximum with the fewest parts, merging must strictly lose.
theorem balanced (s c a b : Int) (hb : 0 < b) (hab : b ≤ a)
    (hm : joined s c (a+b) < split s c a b)
    (ht : b+1 < a → split s c (a-1) (b+1) ≤ split s c a b) :
    2*c < s ∧ a ≤ b+1 := by
  have hg := gain s c a b
  have hp : 0 < s-2*c := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonneg_of_nonpos
      (Int.le_of_lt (Int.mul_pos (show 0 < a by omega) hb)) (Int.not_lt.mp h)
    omega
  refine ⟨by omega, ?_⟩
  apply Classical.byContradiction
  intro h
  have := Int.mul_pos (show 0 < a-b-1 by omega) hp
  have := ht (by omega)
  have := transfer s c a b
  omega

-- A chord certificate eliminates an entire partition for every linear score.
def value (s c a b : Int) := s*a-c*b

theorem chord (s c a b x y u v l r : Int)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hw : 0 < l+r)
    (ha : (l+r)*a = l*x+r*u)
    (hb : c*(l*y+r*v) ≤ c*((l+r)*b)) :
    value s c a b ≤ max (value s c x y) (value s c u v) := by
  let m := max (value s c x y) (value s c u v)
  have hx : value s c x y ≤ m := Int.le_max_left _ _
  have hu : value s c u v ≤ m := Int.le_max_right _ _
  have h1 := Int.mul_le_mul_of_nonneg_left hx hl
  have h2 := Int.mul_le_mul_of_nonneg_left hu hr
  have h3 := congrArg (fun z => s*z) ha
  change value s c a b ≤ m
  apply Classical.byContradiction
  intro h
  have h4 := Int.mul_lt_mul_of_pos_left (Int.not_le.mp h) hw
  unfold value at h1 h2 h4
  grind

end Hadamard.PendantExchange
