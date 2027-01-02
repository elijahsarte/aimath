import CrossCornerCycle

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I}
  {r z x : V} {t w a b : I} {C : Config (V × I)}

omit [Fintype I] in
theorem pair_corner_block (left : CrossLayers G r z)
    (fuel : 40 ≤ C (z,w)) (bad : ¬ Solvable (G □ H) C (r,t))
    (hx : x ∈ left.A) (wb : H.Adj w b) (ba : H.Adj b a) (at' : H.Adj a t) :
    C (x,b) = 0 ∨ C (x,a) = 0 := by
  by_contra! filled
  obtain ⟨u,zu,ux⟩ := left.toNear hx
  have ne : z ≠ x := by
    intro eq
    have := left.members x
    simp [eq,hx] at this
    omega
  have first := ((((Produces.pairs (boxProd_adj_left.mpr zu) 20).trans
    (Produces.pairs (boxProd_adj_left.mpr ux) 10)).trans
    (Produces.pairs (boxProd_adj_right.mpr wb) 5)).add
      (Produces.of_le (le_refl (pile (x,b) 1))))
  rw [fuel_join] at first
  have second := (first.trans (Produces.pairs (boxProd_adj_right.mpr ba) 3)).add
    (Produces.of_le (le_refl (pile (x,a) 1)))
  rw [fuel_join] at second
  apply bad
  refine (Produces.of_le ?_).trans (second.trans
    ((Produces.pairs (boxProd_adj_left.mpr (left.near x hx)) 2).trans
      (Produces.move (boxProd_adj_right.mpr at'))))
  intro q
  by_cases qz : q=(z,w)
  · subst q; simp [pile,Prod.ext_iff,ne,fuel]
  by_cases qb : q=(x,b)
  · subst q; simp [pile,qz,ba.ne]; omega
  by_cases qa : q=(x,a)
  · subst q; simp [pile,qz,qb]; omega
  simp [pile,qz,qb,qa]

omit [DecidableEq V] in
theorem pair_corner_ceiling (D E : Config V) (S : Finset V)
    (missing : ∀ x ∈ S, D x = 0 ∨ E x = 0) :
    2*(ceilingMass D+ceilingMass E) + S.card ≤
      (∑ x,D x)+(∑ x,E x)+2*Fintype.card V := by
  classical
  have point := sum_le_sum (s := univ) fun x _ =>
    show 2*((D x+1)/2) + 2*((E x+1)/2) + (if x ∈ S then 1 else 0) ≤
        D x+E x+2 by
      split
      · next h => rcases missing x h with m|m <;> omega
      · omega
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,card_univ,
    smul_eq_mul] at point
  have eq : univ.filter (fun x => x ∈ S) = S := by ext; simp
  rw [eq] at point
  unfold ceilingMass
  omega
end Pebbling
#print axioms Pebbling.pair_corner_block
#print axioms Pebbling.pair_corner_ceiling
