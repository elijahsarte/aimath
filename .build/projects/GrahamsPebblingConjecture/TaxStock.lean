import MatchTax
namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {V I K : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

variable [Fintype V] [Fintype I] [Fintype K]

theorem tax_stock (e : K × Bool ≃ V)
    (edges : ∀ k, G.Adj (e (k,true)) (e (k,false))) {r : V} {p : ℕ}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    (∑ x, f.weight (fun z => C (x,z))) + 4 ≤
      4*p+3*Fintype.card V+∑ x, f.tax (fun z => C (x,z)) := by
  let D (x : V) (l : I) := C (x,l)
  choose m n cost pay using fun k => f.tax_route (D (e (k,true))) (D (e (k,false))) (edges k)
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
  change (∑ x, f.weight (D x)) + 4 ≤ 4*p+3*Fintype.card V+∑ x, f.tax (D x)
  rw [← match_sum e (fun x => f.weight (D x)),← match_sum e (fun x => f.tax (D x))]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at h total ⊢
  omega

end Pebbling.Row.Frame
