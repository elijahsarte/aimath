import Init

namespace Hadamard.MultiCycles

-- Shifted determinant and the sum of entries of its adjugate.
structure Pair where
  d : Int
  b : Int

def append (x y : Pair) : Pair :=
  ⟨x.d*y.d, x.b*y.d+x.d*y.b⟩

def score (x : Pair) : Int := 4*x.d-x.b

theorem finish (x y : Pair) :
    score (append x y) = score x*y.d-x.d*y.b := by
  unfold score append
  dsimp
  grind

-- Each component contributes exactly once, weighted by all other determinants.
def weights : List Pair → Int
  | [] => 0
  | x :: xs => x.b*(xs.map Pair.d).prod + x.d*weights xs

theorem accumulate (xs : List Pair) (x : Pair) :
    let z := xs.foldl append x
    z.d = x.d*(xs.map Pair.d).prod ∧
    z.b = x.b*(xs.map Pair.d).prod + x.d*weights xs := by
  induction xs generalizing x with
  | nil => simp [weights]
  | cons y ys ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, weights]
    have h := ih (append x y)
    rw [h.1, h.2]
    unfold append
    dsimp
    constructor <;> grind

theorem reorder (xs ys : List Pair) (p : xs.Perm ys) (x : Pair) :
    xs.foldl append x = ys.foldl append x := by
  induction p generalizing x with
  | nil => rfl
  | cons y _ ih => exact ih (append x y)
  | swap y z tail =>
    simp only [List.foldl_cons]
    have h : append (append x z) y = append (append x y) z := by
      unfold append
      dsimp
      congr 1 <;> grind
    rw [h]
  | trans _ _ ih jk => exact (ih x).trans (jk x)

end Hadamard.MultiCycles
