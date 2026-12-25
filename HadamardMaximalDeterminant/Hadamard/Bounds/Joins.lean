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

def deficit (p : Pair) := p.det - p.adj

def joined : List Pair → Pair
  | [] => ⟨1, 0⟩
  | p :: ps => join p (joined ps)

-- Each term omits exactly one factor. No division at a zero deficit.
def terms (acc : Int) : List Pair → Int
  | [] => 0
  | p :: ps => acc * p.adj * (ps.map deficit).prod +
      terms (acc * deficit p) ps

theorem expansion (ps : List Pair) (z : Int) :
    deficit (joined ps) = (ps.map deficit).prod ∧
    z * (joined ps).adj = terms z ps := by
  induction ps generalizing z with
  | nil => simp [joined, deficit, terms]
  | cons p ps ih =>
    obtain ⟨hd, he⟩ := ih (z * deficit p)
    simp only [joined, List.map_cons, List.prod_cons, terms, ← hd, ← he]
    constructor
    · exact complement _ _
    · simp only [deficit, join]
      grind

def feasible : List Pair → Prop
  | [] => True
  | p :: ps => feasible ps ∧ 0 < (joined (p :: ps)).det

def exceptions (ps : List Pair) :=
  (ps.filter fun p => decide (deficit p ≤ 0)).length

theorem exceptions_cons (p : Pair) (ps : List Pair) : exceptions (p :: ps) =
    if deficit p ≤ 0 then exceptions ps + 1 else exceptions ps := by
  by_cases hp : deficit p ≤ 0 <;> simp [exceptions, hp]

theorem signs (ps : List Pair) :
    (exceptions ps = 0 → 0 < deficit (joined ps)) ∧
    (exceptions ps = 1 → deficit (joined ps) ≤ 0) := by
  induction ps with
  | nil => simp [exceptions, joined, deficit]
  | cons p ps ih =>
    have hd : deficit (joined (p :: ps)) = deficit p * deficit (joined ps) :=
      complement _ _
    rw [hd]
    rw [exceptions_cons]
    by_cases hp : deficit p ≤ 0
    · simp [hp]
      exact fun h => Int.mul_nonpos_of_nonpos_of_nonneg hp (Int.le_of_lt (ih.1 h))
    · simp [hp]
      exact ⟨fun h => Int.mul_pos (by omega) (ih.1 h),
        fun h => Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (ih.2 h)⟩

theorem det_cons (p : Pair) (ps : List Pair) : (joined (p :: ps)).det =
    deficit p * (joined ps).det + p.adj * deficit (joined ps) := by
  simp only [joined, join, deficit]
  grind

theorem regular_det (ps : List Pair) (valid : ∀ p ∈ ps, 0 < p.adj)
    (hz : exceptions ps = 0) : 0 < (joined ps).det := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hh : 0 < deficit p ∧ exceptions ps = 0 := by
      by_cases hp : deficit p ≤ 0
      · simp [exceptions, hp] at hz
      · exact ⟨by omega, by simpa [exceptions, hp] using hz⟩
    have ht := ih (fun q h => valid q (List.mem_cons_of_mem _ h)) hh.2
    rw [det_cons]
    exact Int.add_pos (Int.mul_pos hh.1 ht)
      (Int.mul_pos (valid p (by simp)) ((signs ps).1 hh.2))

-- All intermediate Schur tests reduce to one count and the final sign.
theorem criterion (ps : List Pair) (valid : ∀ p ∈ ps, 0 < p.adj) :
    feasible ps ↔ exceptions ps ≤ 1 ∧ 0 < (joined ps).det := by
  induction ps with
  | nil => simp [feasible, exceptions, joined]
  | cons p ps ih =>
    have ha := valid p (by simp)
    have eq := det_cons p ps
    have hs := signs ps
    rw [feasible, ih (fun q h => valid q (List.mem_cons_of_mem _ h))]
    rw [exceptions_cons]
    constructor
    · rintro ⟨⟨hc, ht⟩, h⟩
      refine ⟨?_, h⟩
      split
      · rename_i hp
        by_cases hz : exceptions ps = 0
        · omega
        have := Int.mul_nonpos_of_nonpos_of_nonneg hp (Int.le_of_lt ht)
        have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) (hs.2 (by omega))
        omega
      · exact hc
    · rintro ⟨hc, h⟩
      refine ⟨⟨by split at hc <;> omega, ?_⟩, h⟩
      by_cases hz : exceptions ps = 0
      · exact regular_det ps (fun q h => valid q (List.mem_cons_of_mem _ h)) hz
      split at hc
      · omega
      · rename_i hp
        apply Classical.byContradiction
        intro hn
        have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ deficit p)
          (Int.not_lt.mp hn)
        have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) (hs.2 (by omega))
        omega

theorem joined_perm {xs ys : List Pair} (h : xs.Perm ys) :
    joined xs = joined ys := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp only [joined, ih]
  | swap p q ps =>
    have comm : join q p = join p q := by
      simp only [join, Pair.mk.injEq]
      constructor <;> grind
    simp only [joined, ← associate, comm]
  | trans _ _ ih hj => exact ih.trans hj

theorem feasible_perm {xs ys : List Pair} (h : xs.Perm ys)
    (valid : ∀ p ∈ xs, 0 < p.adj) : feasible xs ↔ feasible ys := by
  have vy : ∀ p ∈ ys, 0 < p.adj := fun p hp => valid p (h.mem_iff.mpr hp)
  have hc : exceptions xs = exceptions ys := (h.filter _).length_eq
  rw [criterion xs valid, criterion ys vy, joined_perm h, hc]

end Hadamard.Joins
