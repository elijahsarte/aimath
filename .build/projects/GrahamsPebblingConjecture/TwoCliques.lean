import CrownPlusPartner
namespace Pebbling
open SimpleGraph Finset
variable {I : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I}

theorem two_clique_partner (side : I → Bool)
    (clique : ∀ i j, side i = side j → i ≠ j → H.Adj i j)
    (t : I) (S : Finset I) (ht : t ∈ S)
    (both : ∀ i, ∃ j ∈ S, side i = side j)
    (residual : ∀ i ∉ S, side i ≠ side t →
      ∃ w ∉ S, side w = side t ∧ H.Adj i w)
    (core : OddPartner (H.induce (S : Set I)) ⟨t,ht⟩ (Fintype.card S)) :
    OddPartner H t (Fintype.card I) := by
  refine OddPartner.extend_order S ht ?_ ?_ core
  · intro i hi far
    have out := mem_compl.mp hi
    have diff : side i ≠ side t := fun e =>
      far (clique i t e (fun h => out (h.symm ▸ ht)))
    obtain ⟨w,hw,eq,edge⟩ := residual i out diff
    exact ⟨w,mem_compl.mpr hw,edge,clique w t eq (fun h => hw (h.symm ▸ ht))⟩
  · intro i hi
    obtain ⟨j,hj,e⟩ := both i
    exact ⟨j,hj,clique i j e (fun h => hi (h.symm ▸ hj))⟩

theorem two_clique_cross (side : I → Bool)
    (clique : ∀ i j, side i = side j → i ≠ j → H.Adj i j)
    (t a b : I) (ab : a ≠ b) (ta : H.Adj t a) (tb : H.Adj t b)
    (ha : side a ≠ side t) (hb : side b ≠ side t) :
    OddPartner H t (Fintype.card I) := by
  have ways : TwoWays H t := by
    intro i ne far
    have diff : side i ≠ side t := fun e => far (clique i t e ne)
    have same (j : I) (h : side j ≠ side t) : side j = side i := by
      cases hj : side j <;> cases hi : side i <;> cases ht : side t <;>
        simp_all
    exact ⟨a,b,ab,ta,tb,clique a i (same a ha) (fun e => far (e ▸ ta.symm)),
      clique b i (same b hb) (fun e => far (e ▸ tb.symm))⟩
  have chain : ExteriorChain 0 H t := ways
  intro V ft de G x p base
  exact chain.partner base
end Pebbling
#print axioms Pebbling.two_clique_partner
#print axioms Pebbling.two_clique_cross
