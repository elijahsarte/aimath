import ForestStocks
import Dense
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-! The walk bound and case split for the original square at target (5,7)
in the one-based labels. -/

namespace Pebbling

open Finset SimpleGraph

local instance : DecidableRel originalLemke.Adj := by
  intro x y
  unfold originalLemke
  infer_instance

private theorem original_to_five (v : Fin 8) :
    ∃ p : originalLemke.Walk v 4, p.length ≤ 3 := by
  fin_cases v
  · exact ⟨.cons (show originalLemke.Adj (0 : Fin 8) 6 from by decide) (.cons (show originalLemke.Adj (6 : Fin 8) 4 from by decide) (.nil)), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (1 : Fin 8) 0 from by decide) (.cons (show originalLemke.Adj (0 : Fin 8) 6 from by decide) (.cons (show originalLemke.Adj (6 : Fin 8) 4 from by decide) (.nil))), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (2 : Fin 8) 3 from by decide) (.cons (show originalLemke.Adj (3 : Fin 8) 4 from by decide) (.nil)), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (3 : Fin 8) 4 from by decide) (.nil), by decide⟩
  · exact ⟨.nil, by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (5 : Fin 8) 4 from by decide) (.nil), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (6 : Fin 8) 4 from by decide) (.nil), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (7 : Fin 8) 4 from by decide) (.nil), by decide⟩

private theorem original_to_seven (v : Fin 8) :
    ∃ p : originalLemke.Walk v 6, p.length ≤ 2 := by
  fin_cases v
  · exact ⟨.cons (show originalLemke.Adj (0 : Fin 8) 6 from by decide) (.nil), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (1 : Fin 8) 0 from by decide) (.cons (show originalLemke.Adj (0 : Fin 8) 6 from by decide) (.nil)), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (2 : Fin 8) 3 from by decide) (.cons (show originalLemke.Adj (3 : Fin 8) 6 from by decide) (.nil)), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (3 : Fin 8) 6 from by decide) (.nil), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (4 : Fin 8) 6 from by decide) (.nil), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (5 : Fin 8) 6 from by decide) (.nil), by decide⟩
  · exact ⟨.nil, by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (7 : Fin 8) 6 from by decide) (.nil), by decide⟩

theorem original_root_5_7_walk_length (v : LemkeSite) :
    ∃ p : originalLemkeSquare.Walk v (4, 6), p.length ≤ 5 := by
  obtain ⟨p, hp⟩ := original_to_five v.1
  obtain ⟨q, hq⟩ := original_to_seven v.2
  let first : originalLemkeSquare.Walk v (4, v.2) := Walk.boxProdLeft originalLemke v.2 p
  let second : originalLemkeSquare.Walk (4, v.2) (4, 6) := Walk.boxProdRight originalLemke 4 q
  have firstLen : first.length = p.length := by exact Walk.length_map _ _
  have secondLen : second.length = q.length := by exact Walk.length_map _ _
  exact ⟨first.append second, by rw [Walk.length_append, firstLen, secondLen]; omega⟩

theorem original_root_5_7_stack_price (C : Config LemkeSite) (v : LemkeSite)
    (bad : ¬ Solvable originalLemkeSquare C (4, 6)) : C v < 32 := by
  obtain ⟨w, hw⟩ := original_root_5_7_walk_length v
  exact (unsolved_stock_below_walk_price w bad).trans_le (Nat.pow_le_pow_right (by decide) hw)

def lemkeSupportSize (C : Config LemkeSite) :=
  (Finset.univ.filter fun v => C v ≠ 0).card

theorem original_root_5_7_sufficient_of_ranges
    (lower : ∀ C : Config LemkeSite, (∑ v, C v) = 64 → lemkeSupportSize C ≤ 31 →
      Solvable originalLemkeSquare C (4, 6))
    (upper : ∀ C : Config LemkeSite, (∑ v, C v) = 64 → 46 ≤ lemkeSupportSize C →
      Solvable originalLemkeSquare C (4, 6))
    (small : ∀ C : Config LemkeSite, (∑ v, C v) = 64 → 32 ≤ lemkeSupportSize C →
      lemkeSupportSize C ≤ 45 → (∀ v, C v ≤ 4) → Solvable originalLemkeSquare C (4, 6))
    (medium : ∀ C : Config LemkeSite, (∑ v, C v) = 64 → 32 ≤ lemkeSupportSize C →
      lemkeSupportSize C ≤ 45 → (∃ v, 5 ≤ C v) → (∀ v, C v ≤ 8) →
        Solvable originalLemkeSquare C (4, 6))
    (large : ∀ C : Config LemkeSite, (∑ v, C v) = 64 → 32 ≤ lemkeSupportSize C →
      lemkeSupportSize C ≤ 45 → (∃ v, 9 ≤ C v) → (∀ v, C v ≤ 31) →
        Solvable originalLemkeSquare C (4, 6))
    (C : Config LemkeSite) (mass : 64 ≤ ∑ v, C v) :
    Solvable originalLemkeSquare C (4, 6) := by
  obtain ⟨D, available, total⟩ := subconfig_of_size C 64 mass
  apply (Produces.of_le available).trans
  by_contra failure
  by_cases sparse : lemkeSupportSize D ≤ 31
  · exact failure (lower D total sparse)
  by_cases dense : 46 ≤ lemkeSupportSize D
  · exact failure (upper D total dense)
  have lo : 32 ≤ lemkeSupportSize D := by omega
  have hi : lemkeSupportSize D ≤ 45 := by omega
  by_cases tiny : ∀ v, D v ≤ 4
  · exact failure (small D total lo hi tiny)
  by_cases heavy : ∃ v, 9 ≤ D v
  · exact failure (large D total lo hi heavy (fun v => Nat.le_pred_of_lt (original_root_5_7_stack_price D v failure)))
  push Not at tiny heavy
  exact failure (medium D total lo hi (tiny.imp fun _ h => h) (fun v => Nat.le_pred_of_lt (heavy v)))


theorem original_square_rooted_order_lower (r : LemkeSite) {p : ℕ}
    (h : ∀ C : Config LemkeSite, p ≤ ∑ v, C v → Solvable originalLemkeSquare C r) : 64 ≤ p := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using order_le_rooted_sufficient r h

/-- The retained five-cycle is determined by the one twin layer kept. -/
def lemkeCycleAt (twin : Fin 8) : Finset (Fin 8) := {0, 1, 2, twin, 6}

def lemkeCycleTarget (twin : Fin 8) : lemkeCycleAt twin := ⟨6, by simp [lemkeCycleAt]⟩

/-- An unsolved original (2,7) placement loses enough mass in all three
five-cycle projections to fall below the retained bound. -/
theorem original_root_2_7_cycle_omission_costs (C : Config (Fin 8 × Fin 8))
    (needed surplus : ℕ) (mass : needed + surplus ≤ ∑ z, C z)
    (core : ∀ j ∈ ({3, 5, 7} : Finset (Fin 8)),
      ∀ D : Config (Fin 8 × lemkeCycleAt j), needed ≤ ∑ z, D z →
        Solvable (originalLemke □ originalLemke.induce (lemkeCycleAt j : Set (Fin 8)))
          D (1, lemkeCycleTarget j))
    (bad : ¬ Solvable originalLemkeSquare C (1, 6)) :
    surplus < layerCost C 4 + layerCost C 3 + layerCost C 5 ∧
    surplus < layerCost C 4 + layerCost C 3 + layerCost C 7 ∧
    surplus < layerCost C 4 + layerCost C 5 + layerCost C 7 := by
  classical
  have bound (j u v : Fin 8) (present : j ∈ ({3, 5, 7} : Finset (Fin 8)))
      (outside : (lemkeCycleAt j)ᶜ = {4, u, v}) (du : (4 : Fin 8) ≠ u)
      (dv : (4 : Fin 8) ≠ v) (distinct : u ≠ v)
      (nearU : originalLemke.Adj u 6) (nearV : originalLemke.Adj v 6) :
      surplus < layerCost C 4 + layerCost C u + layerCost C v := by
    have near : ∀ z ∉ lemkeCycleAt j, originalLemke.Adj z (lemkeCycleTarget j).val := by
      intro z hz
      have out : z ∈ (lemkeCycleAt j)ᶜ := mem_compl.mpr hz
      rw [outside] at out
      rcases mem_insert.mp out with rfl | out
      · change originalLemke.Adj 4 (6 : Fin 8)
        decide
      rcases mem_insert.mp out with rfl | out
      · exact nearU
      · rwa [mem_singleton.mp out]
    have high := omitted_layer_cost_of_unsolved originalLemke originalLemke (lemkeCycleAt j)
      (fun _ => lemkeCycleTarget j) 1 (lemkeCycleTarget j) C needed surplus mass
      near (core j present) bad
    have first : (4 : Fin 8) ∉ ({u, v} : Finset (Fin 8)) := by simp [du, dv]
    have second : u ∉ ({v} : Finset (Fin 8)) := by simp [distinct]
    rw [outside, sum_insert first, sum_insert second, sum_singleton] at high
    omega
  exact ⟨bound 7 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    bound 5 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    bound 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Duplicate site 1, including the edge between the two copies. -/
def lemkeTwinEdges : List (Fin 9 × Fin 9) :=
  originalLemkeEdges.map (fun e => (e.1.castSucc, e.2.castSucc)) ++ [(8, 0), (8, 1), (8, 6)]

def lemkeTwin : SimpleGraph (Fin 9) where
  Adj x y := (x, y) ∈ lemkeTwinEdges ∨ (y, x) ∈ lemkeTwinEdges
  symm := ⟨by intro x y h; exact h.elim Or.inr Or.inl⟩
  loopless := ⟨show ∀ x : Fin 9, ¬ ((x, x) ∈ lemkeTwinEdges ∨ (x, x) ∈ lemkeTwinEdges) by decide⟩

private def twinProject (x : Fin 9) : Fin 8 := Fin.ofNat 8 x.val

local instance : DecidableRel lemkeTwin.Adj := by
  intro x y
  unfold lemkeTwin
  infer_instance

private theorem twin_project_edge : ∀ x y : Fin 9, lemkeTwin.Adj x y →
    twinProject x = twinProject y ∨ originalLemke.Adj (twinProject x) (twinProject y) := by decide

private theorem twin_section : ∀ x : Fin 8, twinProject x.castSucc = x := by decide

theorem original_product_sufficient_of_twin {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph I) {p : ℕ} (bound : Sufficient (lemkeTwin □ H) p) :
    Sufficient (originalLemke □ H) p := by
  apply sufficient_of_weak_retraction (fun z : Fin 9 × I => (twinProject z.1, z.2))
    (fun z : Fin 8 × I => (z.1.castSucc, z.2)) _ _ bound
  · intro z
    exact Prod.ext (twin_section z.1) rfl
  · rintro ⟨x, i⟩ ⟨y, j⟩ (⟨edge, same⟩ | ⟨edge, same⟩)
    · rcases twin_project_edge x y edge with equal | adjacent
      · exact Or.inl (Prod.ext equal same)
      · exact Or.inr (Or.inl ⟨adjacent, same⟩)
    · exact Or.inr (Or.inr ⟨edge, congrArg twinProject same⟩)

private def cycleSite (twin : Fin 8) (i : Fin 5) : Fin 8 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => twin
  | _ => 6

private theorem cycleSite_mem : ∀ twin : Fin 8, ∀ i : Fin 5,
    cycleSite twin i ∈ lemkeCycleAt twin := by decide

private theorem cycleSite_surj : ∀ twin v : Fin 8, v ∈ lemkeCycleAt twin →
    ∃ i : Fin 5, cycleSite twin i = v := by decide

private theorem cycleSite_adj : ∀ twin ∈ ({3, 5, 7} : Finset (Fin 8)), ∀ a b : Fin 5,
    (cycleGraph 5).Adj a b → originalLemke.Adj (cycleSite twin a) (cycleSite twin b) := by decide

theorem original_retained_cycle_sufficient (twin : Fin 8)
    (mem : twin ∈ ({3, 5, 7} : Finset (Fin 8))) {p : ℕ}
    (bound : Sufficient (originalLemke □ cycleGraph 5) p) :
    Sufficient (originalLemke □ originalLemke.induce (lemkeCycleAt twin : Set (Fin 8))) p := by
  let f (i : Fin 5) : lemkeCycleAt twin := ⟨cycleSite twin i, cycleSite_mem twin i⟩
  have onto (v : lemkeCycleAt twin) : ∃ i, f i = v := by
    obtain ⟨i, hi⟩ := cycleSite_surj twin v.val v.property
    exact ⟨i, Subtype.ext hi⟩
  apply sufficient_of_weak_retraction (fun z : Fin 8 × Fin 5 => (z.1, f z.2))
    (fun z : Fin 8 × lemkeCycleAt twin => (z.1, (onto z.2).choose)) _ _ bound
  · intro z
    exact Prod.ext rfl (onto z.2).choose_spec
  · rintro ⟨x, a⟩ ⟨y, b⟩ (⟨edge, same⟩ | ⟨edge, same⟩)
    · exact Or.inr (Or.inl ⟨edge, congrArg f same⟩)
    · exact Or.inr (Or.inr ⟨cycleSite_adj twin mem a b edge, same⟩)

theorem original_root_2_7_twin_cycle_costs (C : Config (Fin 8 × Fin 8))
    (mass : 64 ≤ ∑ z, C z) (bound : Sufficient (lemkeTwin □ cycleGraph 5) 45)
    (bad : ¬ Solvable originalLemkeSquare C (1, 6)) :
    20 ≤ layerCost C 4 + layerCost C 3 + layerCost C 5 ∧
    20 ≤ layerCost C 4 + layerCost C 3 + layerCost C 7 ∧
    20 ≤ layerCost C 4 + layerCost C 5 + layerCost C 7 := by
  exact original_root_2_7_cycle_omission_costs C 45 19 mass
    (fun twin mem D h => original_retained_cycle_sufficient twin mem
      (original_product_sufficient_of_twin _ bound) D h _) bad

private theorem original_to_two (v : Fin 8) :
    ∃ p : originalLemke.Walk v 1, p.length ≤ 3 := by
  fin_cases v
  · exact ⟨.cons (show originalLemke.Adj (0 : Fin 8) 1 from by decide) .nil, by decide⟩
  · exact ⟨.nil, by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (2 : Fin 8) 1 from by decide) .nil, by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (3 : Fin 8) 2 from by decide)
      (.cons (show originalLemke.Adj (2 : Fin 8) 1 from by decide) .nil), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (4 : Fin 8) 3 from by decide)
      (.cons (show originalLemke.Adj (3 : Fin 8) 2 from by decide)
      (.cons (show originalLemke.Adj (2 : Fin 8) 1 from by decide) .nil)), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (5 : Fin 8) 2 from by decide)
      (.cons (show originalLemke.Adj (2 : Fin 8) 1 from by decide) .nil), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (6 : Fin 8) 0 from by decide)
      (.cons (show originalLemke.Adj (0 : Fin 8) 1 from by decide) .nil), by decide⟩
  · exact ⟨.cons (show originalLemke.Adj (7 : Fin 8) 2 from by decide)
      (.cons (show originalLemke.Adj (2 : Fin 8) 1 from by decide) .nil), by decide⟩

theorem original_root_2_7_stack_price (C : Config LemkeSite) (v : LemkeSite)
    (bad : ¬ Solvable originalLemkeSquare C (1, 6)) : C v < 32 := by
  obtain ⟨p, hp⟩ := original_to_two v.1
  obtain ⟨q, hq⟩ := original_to_seven v.2
  let first : originalLemkeSquare.Walk v (1, v.2) := Walk.boxProdLeft originalLemke v.2 p
  let second : originalLemkeSquare.Walk (1, v.2) (1, 6) := Walk.boxProdRight originalLemke 1 q
  have firstLen : first.length = p.length := Walk.length_map _ _
  have secondLen : second.length = q.length := Walk.length_map _ _
  have length : (first.append second).length ≤ 5 := by
    rw [Walk.length_append, firstLen, secondLen]
    omega
  exact (unsolved_stock_below_walk_price (first.append second) bad).trans_le
    (Nat.pow_le_pow_right (by decide) length)

theorem original_root_2_7_sufficient_of_ranges
    (cycleBound : Sufficient (lemkeTwin □ cycleGraph 5) 45)
    (outside : ∀ C : Config LemkeSite, (∑ v, C v) = 64 →
      lemkeSupportSize C ≤ 14 ∨ 46 ≤ lemkeSupportSize C → Solvable originalLemkeSquare C (1, 6))
    (tiny : ∀ C : Config LemkeSite, (∑ v, C v) = 64 → (∀ v, C v ≤ 3) →
      Solvable originalLemkeSquare C (1, 6))
    (middle : ∀ C : Config LemkeSite, (∑ v, C v) = 64 →
      15 ≤ lemkeSupportSize C → lemkeSupportSize C ≤ 45 →
      (∃ v, 4 ≤ C v) → (∀ v, C v ≤ 31) →
      20 ≤ layerCost C 4 + layerCost C 3 + layerCost C 5 →
      20 ≤ layerCost C 4 + layerCost C 3 + layerCost C 7 →
      20 ≤ layerCost C 4 + layerCost C 5 + layerCost C 7 →
      Solvable originalLemkeSquare C (1, 6))
    (C : Config LemkeSite) (mass : 64 ≤ ∑ v, C v) : Solvable originalLemkeSquare C (1, 6) := by
  obtain ⟨D, available, total⟩ := subconfig_of_size C 64 mass
  apply (Produces.of_le available).trans
  by_contra bad
  by_cases far : lemkeSupportSize D ≤ 14 ∨ 46 ≤ lemkeSupportSize D
  · exact bad (outside D total far)
  by_cases small : ∀ v, D v ≤ 3
  · exact bad (tiny D total small)
  push Not at small far
  obtain ⟨cost1, cost2, cost3⟩ := original_root_2_7_twin_cycle_costs D total.ge cycleBound bad
  exact bad (middle D total (by omega) (by omega) (small.imp fun _ h => Nat.succ_le_of_lt h)
    (fun v => Nat.le_pred_of_lt (original_root_2_7_stack_price D v bad)) cost1 cost2 cost3)

end Pebbling
