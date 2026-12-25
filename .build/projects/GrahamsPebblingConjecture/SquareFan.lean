import BranchLift
import CodegreePartner
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ} {X : Finset I}

inductive SquareFan (H : SimpleGraph I) (t : I) : Finset I → Prop
  | empty : SquareFan H t ∅
  | edge {u} (e : H.Adj u t) : SquareFan H t {u}
  | cycle {u v z} (uv : u ≠ v) (zt : z ≠ t)
      (a : H.Adj t u) (b : H.Adj t v) (c : H.Adj u z) (d : H.Adj v z) :
      SquareFan H t {u,v,z}
  | join {A B} (left : SquareFan H t A) (right : SquareFan H t B) (dis : Disjoint A B) :
      SquareFan H t (A ∪ B)

theorem SquareFan.routes (fan : SquareFan H t X) :
    ∀ i ∈ X, ¬ H.Adj i t →
      ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ H.Adj t a ∧ H.Adj t b ∧ H.Adj a i ∧ H.Adj b i := by
  induction fan with
  | empty => simp
  | edge e =>
    intro i hi ne
    exact (ne ((mem_singleton.mp hi).symm ▸ e)).elim
  | @cycle u v z uv _ a b c d =>
    intro i hi ne
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (ne a.symm).elim
    · exact (ne b.symm).elim
    exact ⟨u,by simp,v,by simp,uv,a,b,c,d⟩
  | join _ _ _ left right =>
    intro i hi ne
    rcases mem_union.mp hi with h|h
    · obtain ⟨u,hu,v,hv,w⟩ := left i h ne
      exact ⟨u,mem_union_left _ hu,v,mem_union_left _ hv,w⟩
    obtain ⟨u,hu,v,hv,w⟩ := right i h ne
    exact ⟨u,mem_union_right _ hu,v,mem_union_right _ hv,w⟩

theorem SquareFan.via (fan : SquareFan H t X) : BranchVia H t X := by
  intro i hi ne
  obtain ⟨u,hu,_,_,_,a,_,c,_⟩ := fan.routes i hi ne
  exact ⟨u,hu,c.symm,a.symm⟩

theorem SquareFan.branch (fan : SquareFan H t X)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2)) :
    OddBranch G r p H t X := by
  induction fan with
  | empty =>
    intro C high
    simp at high
    have route := (two (fiberAt C t) high).layer H t
    rw [layer_pile] at route
    refine (Produces.of_le ?_).trans route
    intro ⟨x,j⟩
    by_cases h : j = t <;> simp [layer,fiberAt,h]
  | @edge u e =>
    intro C high
    rw [card_singleton,sum_singleton] at high
    let B := prismStock (fiberAt C t) (fiberAt C u)
    have total : ceilingMass B = layerCost C t + layerCost C u := by
      simp [B,ceilingMass,prismStock,layerCost,fiberAt,Fintype.sum_prod_type,sum_add_distrib,add_comm]
    have hit := odd_clique base two B false (by rw [total,Fintype.card_bool]; exact high)
    exact (Produces.of_le (distinct_supply C e.ne.symm)).trans (edge_prism_double e hit)
  | cycle uv zt a b c d => exact square_branch base two uv zt a b c d
  | join l f dis left right => exact OddBranch.union base two left right l.via f.via dis

variable [Fintype I]

theorem SquareFan.twoWays (fan : SquareFan H t (univ.erase t)) : TwoWays H t := by
  intro i ne far
  obtain ⟨u,_,v,_,w⟩ := fan.routes i (mem_erase.mpr ⟨ne,mem_univ _⟩) far
  exact ⟨u,v,w⟩

theorem SquareFan.product (fan : SquareFan H t (univ.erase t))
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2)) :
    (∀ C : Config (V × I), Fintype.card I*p ≤ ∑ z,C z → Solvable (G □ H) C (r,t)) ∧
    (∀ C : Config (V × I), Fintype.card I*p < ceilingMass C →
      Produces (G □ H) C (pile (r,t) 2)) :=
  ⟨two_ways_product base two fan.twoWays,(fan.branch base two).finish rfl⟩
end Pebbling
#print axioms Pebbling.SquareFan.product
