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
end Pebbling
