import RowBridge
import GatewayCharge

namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {V I K : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

def weight (C : Config I) := f.off C + 4*C t

theorem pair_route (C D : Config I) {x y : V} (edge : G.Adj x y) :
    ∃ k l : ℕ, 2*(f.weight C+f.weight D) ≤ 8*(k+l)+12+f.near C+f.near D ∧
      Produces (H □ G) (layer x C + layer y D) (pile (t,x) k + pile (t,y) l) := by
  have c := f.bounds C
  have d := f.bounds D
  by_cases small : 2*(f.off C+f.off D) ≤ 8*(f.quota C+f.quota D)+12+f.near C+f.near D
  · have pay := ((f.regular C).layer G x).add ((f.regular D).layer G y)
    rw [layer_pile,layer_pile] at pay
    exact ⟨_,_,by unfold weight; omega,pay⟩
  have choice : f.Boost C D ∨ f.Boost D C := by
    by_cases full : 4*f.quota D+4 = f.off D
    · exact f.boost_cases C D (by omega) full
    exact (f.boost_cases D C (by omega) (by omega)).symm
  rcases choice with h|h
  · exact ⟨_,_,by unfold weight; omega,f.boost_transfer C D edge h⟩
  have pay := f.boost_transfer D C edge.symm h
  rw [add_comm, add_comm (pile (t,y) _)] at pay
  exact ⟨_,_,by unfold weight; omega,pay⟩

variable [Fintype V] [Fintype I] [Fintype K]

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem match_sum {M : Type*} [AddCommMonoid M] (e : K × Bool ≃ V) (g : V → M) :
    (∑ k, (g (e (k,true)) + g (e (k,false)))) = ∑ x, g x := by
  simpa only [Fintype.sum_prod_type,Fintype.sum_bool] using e.sum_comp g

theorem matched_stock (e : K × Bool ≃ V)
    (edges : ∀ k, G.Adj (e (k,true)) (e (k,false))) {r : V} {p : ℕ}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    2*(∑ x, f.weight (fun z => C (x,z))) + 8 ≤
      8*p+6*Fintype.card V+∑ x, f.near (fun z => C (x,z)) := by
  let D (x : V) (l : I) := C (x,l)
  choose m n cost pay using fun k => f.pair_route (D (e (k,true))) (D (e (k,false))) (edges k)
  let Q (x : V) := if (e.symm x).2 then m (e.symm x).1 else n (e.symm x).1
  have hit : Produces (H □ G) (∑ x, layer x (D x)) (∑ x, pile (t,x) (Q x)) := by
    rw [← match_sum e,← match_sum e (fun x => pile (t,x) (Q x))]
    apply Produces.sum
    intro k _
    simpa [Q] using pay k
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
  have h := sum_le_sum (s := univ) fun k _ => cost k
  have count : Fintype.card V = Fintype.card K * 2 := by
    rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool]
  have total : (∑ k, (m k+n k)) < p := by
    rw [← match_sum e Q] at low
    simpa [Q] using low
  change 2*(∑ x, f.weight (D x)) + 8 ≤ 8*p+6*Fintype.card V+∑ x, f.near (D x)
  rw [← match_sum e (fun x => f.weight (D x)),← match_sum e (fun x => f.near (D x))]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at h total ⊢
  omega

end Pebbling.Row.Frame
#print axioms Pebbling.Row.Frame.pair_route
#print axioms Pebbling.Row.Frame.matched_stock
