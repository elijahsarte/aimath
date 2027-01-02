import Init

namespace Hadamard.RowCompression

def penalty (k : Int) : Int := k * (k - 1) / 2

-- Charge excess triangle weight to edges and pairs of incident edges.
def triangleCheck (a b c : Int) : Bool :=
  let p := penalty a
  let q := penalty b
  let r := penalty c
  decide (p + q + r ≤ 6 →
    6*a*b*c ≤ 2*(a*b+b*c+c*a+p+q+r) + 6*(p*q+q*r+r*p))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem triangle_charge (i j k : Fin 8) :
    triangleCheck (i.val - 3 : Int) (j.val - 3 : Int) (k.val - 3 : Int) = true := by
  revert i j k
  decide +kernel

def minSquares (s : Nat) := max (2*s) (6*s - 46)

-- Units of 1/1000 in the lower bound for the logarithmic loss.
def loss (s : Nat) := if s ≤ 12 then 290 else if s = 13 then 350 else 381

def momentCheck (s t : Nat) : Bool :=
  let m := s + 2*t
  let v := minSquares s
  let b := 32*m + 2*v + 84*t + 6*t*(t-1)
  decide (loss s * b * (23*560) ≤
    1000 * (m*m*(23*560) + (23*v - 4*s*s)*b))

theorem small_mass (s t : Nat) (lo : 11 ≤ s) (hi : s ≤ 14)
    (hm : s + 2*t ≤ 24) : momentCheck s t = true := by
  have all : ∀ i : Fin 4, ∀ j : Fin 7, momentCheck (11+i.val) j.val = true := by
    decide +kernel
  have h := all ⟨s-11, by omega⟩ ⟨t, by omega⟩
  simp only [Nat.add_sub_of_le lo] at h
  exact h

-- Tangent upper bound for sqrt(2m) at 49 under the radical.
theorem large_mass (m : Nat) (hm : 25 ≤ m) :
    381 * (350 + 4*m) ≤ 1000 * (7*m) := by omega

def scale : Nat := 24 * 1000^4
def exp4 (x : Nat) : Nat :=
  scale + 24*1000^3*x + 12*1000^2*x^2 + 4*1000*x^3 + x^4

def necessary (s : Nat) : Prop :=
  let T := 23 + 8*s
  (2^22 * 662671875)^2 * (T+529) * exp4 (loss s) < 24^23 * T * scale

theorem moment_min (s : Nat) (hs : 11 ≤ s)
    (h : s ≤ 14 → necessary s) : 143 ≤ 23 + 8*s := by
  by_cases hi : 15 ≤ s
  · omega
  have hh := h (by omega)
  have cases : s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 := by omega
  rcases cases with e|e|e|e <;> subst s <;> revert hh <;> unfold necessary <;> decide

end Hadamard.RowCompression

namespace Hadamard.RowCompression

-- det H <= 24^23 suffices before s is known to be nonnegative.
theorem initial_min (T : Nat) (hr : T % 8 = 7)
    (h : (2^22 * 662671875)^2 * (T+529) < 24^23 * T) : 87 ≤ T := by
  simp only [Nat.reducePow, Nat.reduceMul] at h
  omega

def squares : List Int → Int
  | [] => 0
  | d :: ds => d*d + squares ds

theorem degree_bounds (ds : List Int) :
    ds.sum ≤ squares ds ∧ 3*ds.sum - 2*(ds.length : Int) ≤ squares ds := by
  induction ds with
  | nil => simp [squares]
  | cons d ds ih =>
    have h : d ≤ d*d ∧ 3*d - 2 ≤ d*d := by
      by_cases hn : d ≤ 0
      · have := Int.mul_nonneg_of_nonpos_of_nonpos hn hn
        omega
      by_cases hp : 3 ≤ d
      · have := Int.mul_le_mul_of_nonneg_right hp (show 0 ≤ d by omega)
        omega
      have : d = 1 ∨ d = 2 := by omega
      rcases this with e|e <;> subst d <;> decide
    simp only [squares, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

end Hadamard.RowCompression
