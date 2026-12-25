import Init

namespace Hadamard.Sunflower

-- Column sums on the hub, three petals, seven isolated rows and ten-clique.
structure Column where
  hub : Fin 2
  petals : Fin 4
  isolated : Fin 8
  large : Fin 11

def x (c : Column) : Int := 2 * (c.petals.val : Int) - 3
def y (c : Column) : Int := 2 * (c.isolated.val : Int) - 7

def residual (c : Column) : Int :=
  let z := 2 * (c.hub.val : Int) + 1
  let b := 2 * (c.large.val : Int) - 10
  let v := 5 * x c
  let u := v + 5 * y c + 2 * b
  let loss := 195 * (2*b*b - 40) + 300*z*v - 15*v*v + 450*z*z
  9075 * loss - 5 * (195*u + 15*(30*z - 3*v))^2

set_option maxHeartbeats 8000000 in
theorem energy (c : Column) (h : residual c = 0) : x c ^ 2 + y c ^ 2 ≥ 10 := by
  have check : ∀ a : Fin 2, ∀ i : Fin 4, ∀ j : Fin 8, ∀ b : Fin 11,
      let p : Column := ⟨a, i, j, b⟩
      x p ^ 2 + y p ^ 2 < 10 → residual p ≠ 0 := by
    unfold residual x y
    decide +kernel
  have := check c.hub c.petals c.isolated c.large
  change x c ^ 2 + y c ^ 2 < 10 → residual c ≠ 0 at this
  omega

theorem total (cs : List Column) (h : ∀ c ∈ cs, residual c = 0) :
    (cs.map (fun c => x c ^ 2)).sum + (cs.map (fun c => y c ^ 2)).sum ≥
      10 * (cs.length : Int) := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    have step := energy c (h c (by simp))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    omega

theorem impossible (cs : List Column) (n : cs.length = 23)
    (h : ∀ c ∈ cs, residual c = 0)
    (petals : (cs.map (fun c => x c ^ 2)).sum = 63)
    (isolated : (cs.map (fun c => y c ^ 2)).sum = 119) : False := by
  have := total cs h
  omega

end Hadamard.Sunflower
