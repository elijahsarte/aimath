import Init

namespace Hadamard.Joins

structure Pair where
  det : Int
  adj : Int

def join (p q : Pair) : Pair :=
  ⟨p.det*q.det-p.adj*q.adj, p.adj*q.det+p.det*q.adj-2*p.adj*q.adj⟩

def union (p q : Pair) : Pair :=
  ⟨p.det*q.det, p.adj*q.det+p.det*q.adj⟩

-- The two coordinates are sums on opposite sides of the solution
-- of B z = t 1, after clearing a common denominator.
theorem response (p q : Pair) (x y t : Int)
    (left : p.det*x = p.adj*(t-y)) (right : q.det*y = q.adj*(t-x)) :
    (join p q).det*(x+y) = (join p q).adj*t := by
  simp only [join]
  grind

theorem complement (p q : Pair) :
    (join p q).det - (join p q).adj = (p.det-p.adj)*(q.det-q.adj) := by
  simp only [join]
  grind

theorem associate (p q r : Pair) : join (join p q) r = join p (join q r) := by
  simp only [join, Pair.mk.injEq]
  constructor <;> grind

def combine : List Pair → Pair
  | [] => ⟨1, 0⟩
  | p :: ps => union p (combine ps)

-- Each entry records the component and its scaled solution sum.
theorem total (xs : List (Pair × Int)) (t : Int)
    (h : ∀ e ∈ xs, e.1.det*e.2 = e.1.adj*t) :
    (combine (xs.map Prod.fst)).det * (xs.map Prod.snd).sum =
      (combine (xs.map Prod.fst)).adj*t := by
  induction xs with
  | nil => simp [combine]
  | cons e es ih =>
    have head := h e (by simp)
    have tail := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    simp only [List.map_cons, List.sum_cons, combine, union]
    grind

-- Scalar entry of adj(G) X = det(X) adj(X)^T after multiplication
-- by det(X). A sign cofactor has 21 factors of two.
theorem cofactor (d a c : Int) (hd : d ≠ 0)
    (h : d*a = d^2*(2^21*c)) : d*2^21 ∣ a := by
  refine ⟨c, Int.eq_of_mul_eq_mul_left hd ?_⟩
  rw [h]
  grind

-- Split a column into two halves. Any exact solution survives
-- replacing each of the three contributions by its low bits.
theorem screen (x y z d : Int) (h : x + 2*y + z = d) :
    (x % 18446744073709551616 + 2*(y % 18446744073709551616) +
      z % 18446744073709551616 - d % 18446744073709551616) %
        18446744073709551616 = 0 := by
  omega

end Hadamard.Joins
