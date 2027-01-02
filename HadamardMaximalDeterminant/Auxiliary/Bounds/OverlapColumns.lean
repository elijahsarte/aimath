import Init

namespace Hadamard.OverlapColumns

-- Flip each column to make the final singleton positive.
structure Column where
  x : Fin 2
  y : Fin 6
  z : Fin 5
  a : Fin 6
  b : Fin 6
  t : Fin 3

def signSum {n : Nat} (i : Fin n) : Int := 2 * (i.val : Int) + 1 - n

def residual (x y z a b t : Int) : Int :=
  let v := 35*x + 21*y
  let u := v + 21*(a+b) + 30*t + 35
  let q := 70 + 21*(y*y + a*a + b*b) + 30*t*t
  let w := 210*z - 4*v
  144500 * (380 * ((q - 630)*210 + 420*z*v - 4*v*v) + 20*w*w)
    - 1050 * (380*u + 20*w)^2

def valid (p : Column) : Prop :=
  residual (signSum p.x) (signSum p.y) (signSum p.z)
    (signSum p.a) (signSum p.b) (signSum p.t) = 0

def large (p : Column) := signSum p.a + signSum p.b

set_option maxHeartbeats 8000000 in
theorem separation (p : Column) (hp : valid p) :
    0 ≤ large p * (signSum p.t + 2) := by
  have check : ∀ a b : Fin 6, ∀ t : Fin 3,
      (signSum a + signSum b) * (signSum t + 2) < 0 →
      ∀ x : Fin 2, ∀ y : Fin 6, ∀ z : Fin 5,
      residual (signSum x) (signSum y) (signSum z)
        (signSum a) (signSum b) (signSum t) ≠ 0 := by
    decide +kernel
  exact Int.le_of_not_gt fun h => check p.a p.b p.t h p.x p.y p.z hp

theorem impossible (ps : List Column) (h : ∀ p ∈ ps, valid p)
    (pair : (ps.map fun p => large p * signSum p.t).sum = -20)
    (single : (ps.map large).sum = -10) : False := by
  suffices ∀ qs : List Column, (∀ p ∈ qs, valid p) →
      0 ≤ (qs.map fun p => large p * signSum p.t).sum + 2 * (qs.map large).sum by
    have := this ps h
    omega
  intro qs
  induction qs with
  | nil => intro; decide
  | cons p qs ih =>
    intro hv
    have tail := ih fun q hq => hv q (List.mem_cons_of_mem _ hq)
    have head := separation p (hv p (by simp))
    rw [Int.mul_add, Int.mul_comm _ 2] at head
    simp only [List.map_cons, List.sum_cons]
    omega

end Hadamard.OverlapColumns
