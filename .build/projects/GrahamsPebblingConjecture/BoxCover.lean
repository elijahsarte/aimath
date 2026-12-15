import MovePlans
import OriginalLemke
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators

namespace Pebbling.Box
open Finset
abbrev Stock := Config (Fin 8)

structure Cap where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ
  a7 : ℕ

def read (q : Cap) : Stock := fun i => match i.val with
  | 0 => q.a0
  | 1 => q.a1
  | 2 => q.a2
  | 3 => q.a3
  | 4 => q.a4
  | 5 => q.a5
  | 6 => q.a6
  | _ => q.a7

def sum (q : Cap) := q.a0 + q.a1 + q.a2 + q.a3 + q.a4 + q.a5 + q.a6 + q.a7

theorem read_sum (q : Cap) : (∑ i, read q i) = sum q := by
  have eq : (univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
  rw [eq]
  simp [Finset.sum_insert,read,sum,add_assoc]

def Cover (N : ℕ) (P : Stock → Prop) (q : Cap) : Prop :=
  ∀ C : Stock, (∑ x, C x) = N → C ≤ read q → P C

def Need (n : ℕ) (Q : Prop) : Prop := match n with
  | 0 => True
  | _+1 => Q

theorem need {n : ℕ} {Q : Prop} (h : Need n Q) (pos : 0 < n) : Q := by
  cases n with
  | zero => omega
  | succ => exact h

variable {N : ℕ} {P : Stock → Prop}

theorem prune (q : Cap) (small : sum q < N) : Cover N P q := by
  intro C total le
  have h := sum_le_sum (s := univ) (fun i _ => le i)
  rw [read_sum] at h
  omega

theorem cut (q w : Cap) (hit : ∀ C : Stock, (∑ x, C x) = N → read w ≤ C → P C)
    (h0 : Need w.a0 (Cover N P {q with a0 := w.a0 - 1}))
    (h1 : Need w.a1 (Cover N P {q with a1 := w.a1 - 1}))
    (h2 : Need w.a2 (Cover N P {q with a2 := w.a2 - 1}))
    (h3 : Need w.a3 (Cover N P {q with a3 := w.a3 - 1}))
    (h4 : Need w.a4 (Cover N P {q with a4 := w.a4 - 1}))
    (h5 : Need w.a5 (Cover N P {q with a5 := w.a5 - 1}))
    (h6 : Need w.a6 (Cover N P {q with a6 := w.a6 - 1}))
    (h7 : Need w.a7 (Cover N P {q with a7 := w.a7 - 1}))
    : Cover N P q := by
  intro C total inside
  by_cases yes : read w ≤ C
  · exact hit C total yes
  rw [Pi.le_def] at yes
  push Not at yes
  obtain ⟨i,hi⟩ := yes
  fin_cases i
  · change C 0 < w.a0 at hi
    apply need h0 (by omega) C total
    intro j
    fin_cases j <;> first | exact inside _ | exact Nat.le_sub_one_of_lt hi
  · change C 1 < w.a1 at hi
    apply need h1 (by omega) C total
    intro j
    fin_cases j <;> first | exact inside _ | exact Nat.le_sub_one_of_lt hi
  · change C 2 < w.a2 at hi
    apply need h2 (by omega) C total
    intro j
    fin_cases j <;> first | exact inside _ | exact Nat.le_sub_one_of_lt hi
  · change C 3 < w.a3 at hi
    apply need h3 (by omega) C total
    intro j
    fin_cases j <;> first | exact inside _ | exact Nat.le_sub_one_of_lt hi
  · change C 4 < w.a4 at hi
    apply need h4 (by omega) C total
    intro j
    fin_cases j <;> first | exact inside _ | exact Nat.le_sub_one_of_lt hi
  · change C 5 < w.a5 at hi
    apply need h5 (by omega) C total
    intro j
    fin_cases j <;> first | exact inside _ | exact Nat.le_sub_one_of_lt hi
  · change C 6 < w.a6 at hi
    apply need h6 (by omega) C total
    intro j
    fin_cases j <;> first | exact inside _ | exact Nat.le_sub_one_of_lt hi
  · change C 7 < w.a7 at hi
    apply need h7 (by omega) C total
    intro j
    fin_cases j <;> first | exact inside _ | exact Nat.le_sub_one_of_lt hi

theorem finish (N : ℕ) (P : Stock → Prop)
    (proof : Cover N P ⟨N,N,N,N,N,N,N,N⟩) (C : Stock) (h : (∑ i, C i) = N) : P C := by
  apply proof C h
  intro i
  have cap : C i ≤ N := h ▸ single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_univ i)
  fin_cases i <;> exact cap

end Pebbling.Box
