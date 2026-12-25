import Init

/-! Exact forward pebbling capacity of a chain of complete bipartite layers.
Incoming pebbles are individual arrivals, already paid for upstream. -/
namespace Pebbling.Layer

def pairs : List Nat → Nat
  | [] => 0
  | x :: xs => x / 2 + pairs xs

def odds : List Nat → Nat
  | [] => 0
  | x :: xs => x % 2 + odds xs

def capacity (xs : List Nat) (b : Nat) :=
  pairs xs + min b ((b + odds xs) / 2)

/-- Split at most b arrivals among the piles and emit k pebbles. -/
inductive Emit : List Nat → Nat → Nat → Prop
  | nil (b) : Emit [] b 0
  | cons {xs b k} (x a t : Nat) (paid : 2 * t ≤ x + a)
      (rest : Emit xs b k) : Emit (x :: xs) (a + b) (t + k)

theorem upper {xs b k} (h : Emit xs b k) : k ≤ capacity xs b := by
  induction h with
  | nil => simp [capacity, pairs, odds]
  | cons x a t paid rest ih =>
    unfold capacity at *
    simp only [pairs, odds]
    omega

/-- Spend one arrival on each odd pile while possible. The last pile
absorbs every remaining arrival, including any unusable singleton. -/
theorem sharp (xs : List Nat) (ne : xs ≠ []) (b : Nat) :
    Emit xs b (capacity xs b) := by
  induction xs generalizing b with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      have eq : capacity [x] b = (x + b) / 2 := by
        simp only [capacity, pairs, odds]
        omega
      rw [eq]
      simpa using Emit.cons x b ((x + b) / 2) (by omega) (Emit.nil 0)
    · let a := min b (x % 2)
      have eq : capacity (x :: xs) b = (x + a) / 2 + capacity xs (b - a) := by
        simp only [capacity, pairs, odds, a]
        omega
      have split : a + (b - a) = b := by unfold a; omega
      have h := Emit.cons x a ((x + a) / 2) (by omega) (ih empty (b - a))
      rw [split] at h
      rw [eq]
      exact h

/-- Invert the two independent bounds on extra pairs. -/
def need (xs : List Nat) (k : Nat) :=
  let d := k - pairs xs
  max d (2 * d - odds xs)

theorem inverse (xs : List Nat) (b k : Nat) :
    k ≤ capacity xs b ↔ need xs k ≤ b := by
  simp only [capacity, need]
  omega

inductive Through : List (List Nat) → Nat → Nat → Prop
  | done (b) : Through [] b b
  | step {xs layers b k n} (first : Emit xs b k) (tail : Through layers k n) :
      Through (xs :: layers) b n

def required : List (List Nat) → Nat → Nat
  | [], goal => goal
  | xs :: layers, goal => need xs (required layers goal)

theorem exact_threshold (layers : List (List Nat)) (valid : [] ∉ layers)
    (b goal : Nat) :
    (∃ n, Through layers b n ∧ goal ≤ n) ↔ required layers goal ≤ b := by
  induction layers generalizing b with
  | nil =>
    constructor
    · rintro ⟨n, h, hn⟩
      cases h
      exact hn
    · exact fun h => ⟨b, .done b, h⟩
  | cons xs layers ih =>
    have ne : xs ≠ [] := by intro h; subst xs; simp at valid
    have tail : [] ∉ layers := fun h => valid (List.mem_cons_of_mem _ h)
    rw [required, ← inverse]
    constructor
    · rintro ⟨n, h, hn⟩
      cases h with
      | step first rest =>
        exact Nat.le_trans ((ih tail _).mp ⟨n, rest, hn⟩) (upper first)
    · intro h
      obtain ⟨n, rest, hn⟩ := (ih tail _).mpr h
      exact ⟨n, .step (sharp xs ne b) rest, hn⟩

end Pebbling.Layer
