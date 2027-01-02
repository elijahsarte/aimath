import CrossCenteredLayer
import CrossSharperCycle

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} [DecidableRel H.Adj]
  {r z a : V} {t w b : I} {C : Config (V × I)}

omit [DecidableEq V] in
theorem CrossLayers.toNear (f : CrossLayers G r z) (ha : a ∈ f.A) :
    ∃ u, G.Adj z u ∧ G.Adj u a :=
  let ⟨u,hu,edge⟩ := f.back a ha
  ⟨u,f.far u hu,edge⟩

theorem corner_block (left : CrossLayers G r z) (right : CrossLayers H t w)
    (large : 48 ≤ C (z,w)) (bad : ¬ Solvable (G □ H) C (r,t))
    (ha : a ∈ left.A) (hb : b ∈ right.A) : C (a,b) = 0 := by
  by_contra! filled
  obtain ⟨u,zu,ua⟩ := left.toNear ha
  obtain ⟨v,wv,vb⟩ := right.toNear hb
  have ne : z ≠ a := by
    intro eq
    have := left.members a
    simp [eq,ha] at this
    omega
  have step := (((Produces.pairs (boxProd_adj_left.mpr (zu : G.Adj z u)) 24).trans
    (Produces.pairs (boxProd_adj_left.mpr ua) 12)).trans
    (Produces.pairs (boxProd_adj_right.mpr wv) 6)).trans
    (Produces.pairs (boxProd_adj_right.mpr vb) 3)
    |>.add (Produces.of_le (le_refl (pile (a,b) 1)))
  rw [fuel_join] at step
  apply bad
  refine (Produces.of_le ?_).trans (step.trans
    ((Produces.pairs (boxProd_adj_left.mpr (left.near a ha)) 2).trans
      (Produces.move (boxProd_adj_right.mpr (right.near b hb)))))
  intro q
  by_cases e : q=(z,w)
  · subst q; simp [pile,Prod.ext_iff,ne,large]
  by_cases f : q=(a,b)
  · subst q; simp [pile,e]; omega
  simp [pile,e,f]

theorem corner_ceiling (D : Config V) (X : Finset V)
    (empty : ∀ x ∈ X, D x = 0) :
    2*ceilingMass D + X.card ≤ (∑ x,D x) + Fintype.card V := by
  have bound := sum_le_sum (s := univ) fun x _ =>
    show 2*((D x+1)/2) + (if x ∈ X then 1 else 0) ≤ D x + 1 by
      split
      · next h => simp [empty x h]
      · omega
  simpa [ceilingMass,sum_add_distrib,← mul_sum,← sum_filter] using bound

end Pebbling
#print axioms Pebbling.corner_block
#print axioms Pebbling.corner_ceiling
