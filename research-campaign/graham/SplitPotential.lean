import Pebbling
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- OpenAI Codex. A degree obstruction at distance at least three. -/
namespace Pebbling.SplitPotential
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x r : V}

def score (G : SimpleGraph V) [DecidableRel G.Adj] (x r v : V) (m : ℕ) :=
  if v = x then m / 2 else if v = r then 4*m else if G.Adj x v then m
  else if G.Adj r v then 2*m else 2*(m/2)

def W (G : SimpleGraph V) [DecidableRel G.Adj] (x r : V) (C : Config V) :=
  ∑ v, score G x r v (C v)

private theorem add_one (C : Config V) (v : V) (m : ℕ) :
    W G x r (C + pile v m) + score G x r v (C v) =
    W G x r C + score G x r v (C v+m) := by
  have aux (n : ℕ) : score G x r v n =
      ∑ u, if u = v then score G x r v n else 0 := by simp
  unfold W
  rw [aux (C v),aux (C v+m),← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h : u = v <;> simp [h,pile,add_comm]

theorem obstruction (ne : x ≠ r) (far : ¬ G.Adj x r)
    (sep : ∀ v, G.Adj x v → ¬ G.Adj r v)
    (C : Config V) (small : W G x r C ≤ 3) : ¬ Solvable G C r := by
  rintro ⟨R,path⟩
  have decrease {A B : Config V} (moves : Moves G A B) : W G x r B ≤ W G x r A := by
    induction moves with
    | refl => exact le_rfl
    | tail _ step ih =>
      apply le_trans _ ih
      cases step with
      | @move F v w e =>
        have out := add_one (G:=G) (x:=x) (r:=r) F v 2
        have inn := add_one (G:=G) (x:=x) (r:=r) F w 1
        suffices score G x r w (F w+1) + score G x r v (F v) ≤
            score G x r w (F w) + score G x r v (F v+2) by omega
        by_cases hw : w = r
        · subst w
          have hv : v ≠ x := by rintro rfl; exact far e
          simp [score,hv,e.ne,ne.symm,e.symm,show ¬ G.Adj x v from
            fun h => sep v h e.symm]
          omega
        by_cases hv : v = x
        · subst v
          simp [score,hw,e.ne.symm,e]
          omega
        unfold score
        split_ifs <;> omega
  have root := single_le_sum (f:=fun v => score G x r v ((pile r 1 + R) v))
    (fun i _ => Nat.zero_le _) (mem_univ r)
  have bound := le_trans root ((decrease path).trans small)
  simp [score,ne.symm,pile] at bound
  omega

#print axioms obstruction

theorem degree_bound (ne : x ≠ r) (far : ¬ G.Adj x r)
    (sep : ∀ v, G.Adj x v → ¬ G.Adj r v)
    (g : ℕ) (hg : Sufficient G (Fintype.card V + g)) :
    6 ≤ (univ.filter (G.Adj x)).card + (univ.filter (G.Adj r)).card + g := by
  let C : Config V := fun v => if v=x then 7 else if v=r ∨ G.Adj x v ∨ G.Adj r v
    then 0 else 1
  have weight : W G x r C ≤ 3 := by
    have eq : W G x r C = ∑ v : V, if v=x then 3 else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases hx : v=x
      · simp [score,C,hx]
      by_cases hr : v=r
      · simp [score,C,hr,ne.symm]
      by_cases a : G.Adj x v <;> by_cases b : G.Adj r v <;> simp [score,C,hx,hr,a,b]
    simp [eq]
  have mass : (∑ v, C v) + (univ.filter (G.Adj x)).card +
      (univ.filter (G.Adj r)).card + 1 = Fintype.card V + 6 := by
    have ct (u : V) : (univ.filter (G.Adj u)).card =
        ∑ v, if G.Adj u v then 1 else 0 := by rw [← sum_filter]; simp
    have eq : (∑ v, C v) + (univ.filter (G.Adj x)).card +
        (univ.filter (G.Adj r)).card + (∑ v : V, if v=r then 1 else 0) =
        (∑ _v : V, (1:ℕ)) + ∑ v : V, if v=x then 6 else 0 := by
      rw [ct,ct,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      by_cases hx : v=x
      · subst v
        simp [C,ne,show ¬G.Adj r x from fun e => far e.symm]
      by_cases hr : v=r
      · subst v
        simp [C,hx,far]
      by_cases e : G.Adj x v
      · simp [C,hx,hr,e,sep v e]
      by_cases f : G.Adj r v <;> simp [C,hx,hr,e,f]
    simpa using eq
  by_contra! bad
  exact obstruction ne far sep C weight (hg C (by omega) r)

#print axioms degree_bound
end Pebbling.SplitPotential
