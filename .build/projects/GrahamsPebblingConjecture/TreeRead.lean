import TreeProductOdd

namespace Pebbling.RootTree
open Finset SimpleGraph
variable {V W : Type*} [DecidableEq W] {H : SimpleGraph W} {T : Shape} {t : W}

def copies : {T : Shape} → {t : W} → Layout H T t → W → ℕ
  | _, t, .tip _, w => if w = t then 1 else 0
  | _, t, .fork _ _ c, w => (if w = t then 1 else 0) + ∑ i, copies (c i) w

def readLoad (C : W → ℕ) : {T : Shape} → {t : W} → Layout H T t → Load T
  | _, t, .tip _ => .tip (C t)
  | _, t, .fork _ _ c => .fork (C t) (fun i => readLoad C (c i))

theorem read_mass [Fintype W] (l : Layout H T t) (C : W → ℕ) :
    mass (readLoad C l) = ∑ w, copies l w * C w := by
  induction l with
  | tip t => simp [mass,readLoad,copies,ite_mul]
  | fork s edges c ih =>
    simp only [mass,readLoad,copies,Nat.add_mul,sum_mul,sum_add_distrib,ih]
    rw [sum_comm (f := fun w i => copies (c i) w * C w)]
    simp [ite_mul]

theorem read_units [Fintype W] (l : Layout H T t) (C : W → ℕ) :
    units (readLoad C l) = ∑ w, copies l w * ((C w+1)/2) := by
  induction l with
  | tip t => simp [units,readLoad,copies,ite_mul]
  | fork s edges c ih =>
    simp only [units,readLoad,copies,Nat.add_mul,sum_mul,sum_add_distrib,ih]
    rw [sum_comm (f := fun w i => copies (c i) w * ((C w+1)/2))]
    simp [ite_mul]

variable [DecidableEq V]

theorem read_column (l : Layout H T t) (C : W → ℕ) (x y : V) (w : W) :
    atColumn x l (readLoad C l) (y,w) = if y=x then copies l w * C w else 0 := by
  induction l with
  | tip t =>
    by_cases hx : y=x <;> by_cases hw : w=t <;> simp [atColumn,readLoad,pile,copies,hx,hw]
  | @fork n f t s edges c ih =>
    simp only [atColumn,readLoad,Pi.add_apply,Finset.sum_apply,ih,copies,Nat.add_mul,sum_mul]
    by_cases hx : y=x <;> by_cases hw : w=t <;> simp [pile,hx,hw]

def readAll (l : Layout H T t) (C : Config (V × W)) : V → Load T :=
  fun x => readLoad (fun w => C (x,w)) l

variable [Fintype V]

theorem read_stock (l : Layout H T t) (C : Config (V × W)) (z : V × W) :
    layoutStock l (readAll l C) z = copies l z.2 * C z := by
  obtain ⟨y,w⟩ := z
  simp [layoutStock,readAll,Finset.sum_apply,read_column]

end Pebbling.RootTree
#print axioms Pebbling.RootTree.read_stock
