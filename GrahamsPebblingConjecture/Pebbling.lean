import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup

/-! Pebbling by finite sequences of legal moves on a simple graph. -/

namespace Pebbling

open Finset SimpleGraph

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

abbrev Config (V : Type*) := V → ℕ

def pile (v : V) (k : ℕ) : Config V := fun w => if w = v then k else 0

private theorem pile_add (v : V) (k l : ℕ) :
    pile v (k + l) = pile v k + pile v l := by
  ext w
  by_cases h : w = v <;> simp [pile, h]

/-- A move consumes exactly two pebbles and deposits exactly one on a neighbor. -/
inductive Step (G : SimpleGraph V) : Config V → Config V → Prop
  | move (R : Config V) {v w : V} (h : G.Adj v w) :
      Step G (R + pile v 2) (R + pile w 1)

abbrev Moves (G : SimpleGraph V) := Relation.ReflTransGen (Step G)

/-- Extra pebbles after the final legal move may be left anywhere. -/
def Produces (G : SimpleGraph V) (C D : Config V) : Prop :=
  ∃ R, Moves G C (D + R)

def Solvable (G : SimpleGraph V) (C : Config V) (r : V) : Prop :=
  Produces G C (pile r 1)

def Sufficient [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ C : Config V, k ≤ ∑ v, C v → ∀ r, Solvable G C r

def HasPebblingNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsLeast {b | Sufficient G b} k

private theorem moves_add {G : SimpleGraph V} {C D : Config V}
    (h : Moves G C D) (F : Config V) : Moves G (C + F) (D + F) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    cases step with
    | move R adj =>
      exact ih.tail (by simpa [add_right_comm] using Step.move (R + F) adj)

namespace Produces

theorem of_le {G : SimpleGraph V} {C D : Config V} (h : D ≤ C) : Produces G C D := by
  refine ⟨C - D, ?_⟩
  have eq : D + (C - D) = C := by
    funext v
    exact Nat.add_sub_of_le (h v)
  rw [eq]

theorem trans {G : SimpleGraph V} {C D E : Config V}
    (h : Produces G C D) (k : Produces G D E) : Produces G C E := by
  obtain ⟨R, hr⟩ := h
  obtain ⟨S, hs⟩ := k
  exact ⟨S + R, by simpa [add_assoc] using hr.trans (moves_add hs R)⟩

theorem add {G : SimpleGraph V} {C D E F : Config V}
    (h : Produces G C D) (k : Produces G E F) : Produces G (C + E) (D + F) := by
  obtain ⟨R, hr⟩ := h
  obtain ⟨S, hs⟩ := k
  refine ⟨R + S, ?_⟩
  have second : Moves G ((D + R) + E) ((D + R) + (F + S)) := by
    simpa only [add_comm E (D + R), add_comm (F + S) (D + R)] using moves_add hs (D + R)
  convert (moves_add hr E).trans second using 1
  ac_rfl

theorem sum {G : SimpleGraph V} {α : Type*} (s : Finset α)
    (C D : α → Config V) (h : ∀ a ∈ s, Produces G (C a) (D a)) :
    Produces G (∑ a ∈ s, C a) (∑ a ∈ s, D a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (of_le (G := G) (le_refl (0 : Config V)))
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun b hb => h b (mem_insert_of_mem hb)))

theorem move {G : SimpleGraph V} {v w : V} (h : G.Adj v w) :
    Produces G (pile v 2) (pile w 1) := by
  refine ⟨0, ?_⟩
  simpa using (Relation.ReflTransGen.single (Step.move 0 h))

theorem pairs {G : SimpleGraph V} {v w : V} (h : G.Adj v w) (k : ℕ) :
    Produces G (pile v (2 * k)) (pile w k) := by
  induction k with
  | zero =>
    apply of_le
    intro z
    simp [pile]
  | succ k ih =>
    rw [Nat.mul_succ, pile_add, pile_add w k 1]
    exact ih.add (move h)

end Produces

def layer (i : I) (C : Config V) : Config (V × I) :=
  fun z => if z.2 = i then C z.1 else 0

omit [DecidableEq V] in
theorem layer_add (i : I) (C D : Config V) :
    layer i (C + D) = layer i C + layer i D := by
  ext z
  by_cases h : z.2 = i <;> simp [layer, h]

theorem layer_pile (i : I) (x : V) (k : ℕ) :
    layer i (pile x k) = pile (x, i) k := by
  ext ⟨v, j⟩
  by_cases hj : j = i <;> by_cases hv : v = x <;> simp [layer, pile, hv, hj, Prod.ext_iff]

private theorem moves_layer {G : SimpleGraph V} (H : SimpleGraph I) (i : I)
    {C D : Config V} (h : Moves G C D) :
    Moves (G □ H) (layer i C) (layer i D) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    cases step with
    | move B adj =>
      apply ih.tail
      rw [layer_add, layer_add, layer_pile, layer_pile]
      exact Step.move (layer i B) (boxProd_adj_left.mpr adj)

theorem Produces.layer {G : SimpleGraph V} (H : SimpleGraph I) (i : I)
    {C D : Config V} (h : Produces G C D) :
    Produces (G □ H) (Pebbling.layer i C) (Pebbling.layer i D) := by
  obtain ⟨R, hr⟩ := h
  exact ⟨Pebbling.layer i R, by simpa only [layer_add] using moves_layer H i hr⟩

/-- One spare pebble crosses any occupied simple path, leaving a pair at its endpoint. -/
private theorem walk_transport {G : SimpleGraph V} {x r : V} (p : G.Walk x r) :
    Produces G ((fun v => p.support.count v) + pile x 1) (pile r 2) := by
  induction p with
  | @nil a =>
    apply Produces.of_le
    intro v
    by_cases h : v = a <;> simp [pile, h, Ne.symm]
  | @cons a b c edge p ih =>
    have supply : (fun v => (Walk.cons edge p).support.count v) =
        (fun v => p.support.count v) + pile a 1 := by
      funext v
      by_cases h : a = v <;> simp [Walk.support_cons, pile, h, Ne.symm]
    rw [supply, add_assoc, ← pile_add]
    exact ((Produces.of_le (le_refl (fun v => p.support.count v))).add
      (Produces.move edge)).trans ih

theorem occupied_path {G : SimpleGraph V} (hg : G.Connected) (x r : V) :
    Produces G ((fun _ => 1) + pile x 1) (pile r 2) := by
  obtain ⟨p, hp⟩ := hg.exists_isPath x r
  apply Produces.trans _ (walk_transport p)
  apply Produces.of_le
  intro v
  exact Nat.add_le_add_right (List.nodup_iff_count_le_one.mp hp.support_nodup v) _

end Pebbling
