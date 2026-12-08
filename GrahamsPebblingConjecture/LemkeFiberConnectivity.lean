import OriginalLemke

/-! Exact factor connectivity after deleting up to two vertices. -/

namespace Pebbling

open Finset SimpleGraph

instance : DecidableRel originalLemke.Adj := by
  intro x y
  unfold originalLemke
  infer_instance

def fiberStep (allowed present : Finset (Fin 8)) : Finset (Fin 8) :=
  present ∪ allowed.filter (fun v => ∃ u ∈ present, originalLemke.Adj u v)

def fiberReached (allowed : Finset (Fin 8)) (root : Fin 8) : ℕ → Finset (Fin 8)
  | 0 => if root ∈ allowed then {root} else ∅
  | n + 1 => fiberStep allowed (fiberReached allowed root n)

theorem fiberReached_walk {allowed : Finset (Fin 8)} {root v : Fin 8} {n : ℕ}
    (found : v ∈ fiberReached allowed root n) :
    ∃ walk : originalLemke.Walk root v, ∀ x ∈ walk.support, x ∈ allowed := by
  induction n generalizing v with
  | zero =>
      by_cases belongs : root ∈ allowed
      · have eq : v = root := by simpa [fiberReached, belongs] using found
        subst v
        refine ⟨Walk.nil, ?_⟩
        simpa using belongs
      · simp [fiberReached, belongs] at found
  | succ n ih =>
      rw [fiberReached, fiberStep, mem_union] at found
      rcases found with known | arrived
      · exact ih known
      · obtain ⟨hv, u, hu, edge⟩ := mem_filter.mp arrived
        obtain ⟨walk, inside⟩ := ih hu
        refine ⟨walk.concat edge, ?_⟩
        intro x hx
        rw [Walk.support_concat, List.mem_append] at hx
        rcases hx with old | last
        · exact inside x old
        · rw [List.mem_singleton.mp last]
          exact hv

def originalFiberLobe (removed : Finset (Fin 8)) : Finset (Fin 8) :=
  if removed = {0, 2} then {1}
  else if removed = {1, 6} then {0}
  else if removed = {2, 6} then {0, 1}
  else ∅

def mainFiber (a b : Fin 8) : Finset (Fin 8) :=
  (univ.erase a |>.erase b) \ originalFiberLobe {a, b}

def originalFiberAnchor (a b : Fin 8) : Fin 8 :=
  if a = 3 ∨ b = 3 then
    if a = 4 ∨ b = 4 then 5 else 4
  else 3

theorem original_fiber_cut_census (a b : Fin 8) :
    fiberReached (mainFiber a b) (originalFiberAnchor a b) 7 = mainFiber a b := by
  revert a b
  decide

theorem original_fiber_lobe_isolated (a b u v : Fin 8)
    (outside : u ∈ originalFiberLobe {a, b}) (inside : v ∈ mainFiber a b) :
    ¬ originalLemke.Adj u v := by
  revert a b u v
  decide


theorem original_fiber_star_anchor :
    ∀ v ∈ ({3, 4, 5, 7} : Finset (Fin 8)), originalLemke.Adj 6 v := by
  decide

theorem original_fiber_star_connected :
    fiberReached {3, 4, 5, 7} 4 3 = {3, 4, 5, 7} := by
  decide

theorem surviving_high_coordinate_in_main_fiber (a b v : Fin 8)
    (high : 2 ≤ v.val) (first : v ≠ a) (second : v ≠ b) : v ∈ mainFiber a b := by
  revert a b v
  decide

theorem original_main_fiber_has_four (a b : Fin 8) : 4 ≤ (mainFiber a b).card := by
  revert a b
  decide

theorem original_main_fiber_has_five (a b : Fin 8) (cut : ({a, b} : Finset (Fin 8)) ≠ {2, 6}) :
    5 ≤ (mainFiber a b).card := by
  revert a b
  decide

theorem original_fiber_lobe_zero_requires_six (a b : Fin 8)
    (survives : (0 : Fin 8) ≠ a ∧ (0 : Fin 8) ≠ b)
    (detached : (0 : Fin 8) ∉ mainFiber a b) : (6 : Fin 8) ∈ ({a, b} : Finset (Fin 8)) := by
  revert a b
  decide

theorem original_fiber_lobe_one_requires_two (a b : Fin 8)
    (survives : (1 : Fin 8) ≠ a ∧ (1 : Fin 8) ≠ b)
    (detached : (1 : Fin 8) ∉ mainFiber a b) : (2 : Fin 8) ∈ ({a, b} : Finset (Fin 8)) := by
  revert a b
  decide

theorem common_surviving_column {V : Type*} [DecidableEq V]
    (columns first second : Finset V)
    (enough : 5 ≤ columns.card) (firstHoles : first.card ≤ 2) (secondHoles : second.card ≤ 2) :
    ∃ v ∈ columns, v ∉ first ∧ v ∉ second := by
  by_contra absent
  have excluded : columns ⊆ first ∪ second := by
    intro v hv
    by_cases hfirst : v ∈ first
    · exact mem_union.mpr (Or.inl hfirst)
    · by_cases hsecond : v ∈ second
      · exact mem_union.mpr (Or.inr hsecond)
      · exact (absent ⟨v, hv, hfirst, hsecond⟩).elim
  have le := card_le_card excluded
  have upper := card_union_le first second
  omega
theorem closed_cut_contains_walk {V : Type*} {G : SimpleGraph V}
    {holes component : Set V} {a b : V} (path : G.Walk a b)
    (closed : ∀ {x y}, x ∈ component → y ∉ holes → G.Adj x y → y ∈ component)
    (start : a ∈ component) (surviving : ∀ v ∈ path.support, v ∉ holes) : b ∈ component := by
  induction path with
  | nil => exact start
  | @cons u v w edge rest ih =>
      apply ih (closed start (surviving v (by simp)) edge)
      intro x hx
      exact surviving x (by simp [hx])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem original_high_pairs_have_cross_edge (a b c d : Fin 8)
    (high : 2 ≤ a.val ∧ 2 ≤ b.val ∧ 2 ≤ c.val ∧ 2 ≤ d.val)
    (disjoint : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    originalLemke.Adj a c ∨ originalLemke.Adj a d ∨
      originalLemke.Adj b c ∨ originalLemke.Adj b d := by
  revert a b c d
  decide

end Pebbling
