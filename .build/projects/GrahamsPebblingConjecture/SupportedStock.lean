import CascadeRows
import FinalNeighbor

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem pile_neighbor {v : V} (ne : v ≠ r) (pay : Solvable G (pile v p) r) :
    ∃ w, G.Adj v w := by
  by_contra isolated
  have frozen {D : Config V} (run : Moves G (pile v p) D) : D = pile v p := by
    induction run with
    | refl => rfl
    | tail _ step ih =>
      cases step with
      | @move R i j edge =>
        by_cases e : i = v
        · subst i
          exact (isolated ⟨j,edge⟩).elim
        have eq := congrFun ih i
        simp [pile,e] at eq
  obtain ⟨D,run⟩ := pay
  have eq := congrFun (frozen run) r
  simp [pile,ne.symm] at eq

variable [Fintype V] [Fintype I]

omit [DecidableEq I] [Fintype I] in
theorem rooted_supported (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (large : 1 < Fintype.card V) : Row.supported G univ := by
  have pay (i) := base (pile i p) (by simp [pile])
  intro i _
  by_cases ne : i = r
  · subst i
    obtain ⟨x,_,y,_,xy⟩ := one_lt_card.mp (show 1 < (univ : Finset V).card by simpa using large)
    have diff : ∃ v, r ≠ v := by
      by_cases e : r = x
      · exact ⟨y,by rwa [e]⟩
      exact ⟨x,e⟩
    obtain ⟨v,n⟩ := diff
    obtain ⟨w,edge,_⟩ := final_neighbor (by simp [pile,n] : pile v p r = 0) (pay v)
    exact ⟨w,mem_univ _,edge.symm⟩
  obtain ⟨w,edge⟩ := pile_neighbor ne (pay i)
  exact ⟨w,mem_univ _,edge⟩

namespace Row.Frame
variable (f : Frame H t)

theorem supported_stock (ok : supported G univ)
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    2*(∑ x, f.weight (fun z => C (x,z))) + 8 ≤
      8*p+6*Fintype.card V+∑ x, f.near (fun z => C (x,z)) := by
  let D (x : V) (l : I) := C (x,l)
  obtain ⟨Q,hit,cost⟩ := f.sweep univ ok D
  unfold pack at hit
  have low : (∑ x, Q x) < p := by
    by_contra! large
    have mapped := hit.map (boxProdComm H G).toHom
    change Produces (G □ H) (pushConfig Prod.swap _) (pushConfig Prod.swap _) at mapped
    have src : pushConfig Prod.swap (∑ x, layer x (D x)) = C := by
      ext ⟨x,l⟩
      simp [pushConfig,pile,layer,D,Finset.sum_apply,Fintype.sum_prod_type,ite_and]
    have dst : pushConfig Prod.swap (∑ x, pile (t,x) (Q x)) = layer t Q := by
      rw [push_sum]
      ext ⟨x,l⟩
      simp only [push_pile,Finset.sum_apply]
      by_cases eq : l = t <;> simp [pile,layer,eq]
    rw [src,dst] at mapped
    have final := (base Q large).layer H t
    rw [layer_pile] at final
    exact fail (mapped.trans final)
  rw [card_univ] at cost
  change 2*(∑ x, f.weight (D x)) + 8 ≤ 8*p+6*Fintype.card V+∑ x, f.near (D x)
  omega

end Row.Frame
end Pebbling
#print axioms Pebbling.Row.Frame.supported_stock
