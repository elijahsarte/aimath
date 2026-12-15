import RowMatching
namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {V I K : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

variable {U : Type*} [Fintype U] [Fintype V] [Fintype I] [Fintype K]

omit [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem partial_sum {M : Type*} [AddCommMonoid M] (e : (K × Bool) ⊕ U ≃ V) (g : V → M) :
    (∑ k, (g (e (.inl (k,true))) + g (e (.inl (k,false))))) + (∑ u, g (e (.inr u))) = ∑ x, g x := by
  simpa only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool] using e.sum_comp g

theorem partial_stock (e : (K × Bool) ⊕ U ≃ V)
    (edges : ∀ k, G.Adj (e (.inl (k,true))) (e (.inl (k,false)))) {r : V} {p : ℕ}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    2*(∑ x, f.weight (fun z => C (x,z))) + 8 ≤
      8*p+6*Fintype.card V+2*Fintype.card U+∑ x, f.near (fun z => C (x,z)) := by
  let D (x : V) (l : I) := C (x,l)
  choose m n cost pay using fun k => f.pair_route (D (e (.inl (k,true)))) (D (e (.inl (k,false)))) (edges k)
  let single (u : U) := D (e (.inr u)) t+f.quota (D (e (.inr u)))
  let Q (x : V) := Sum.elim (fun z : K × Bool => if z.2 then m z.1 else n z.1) single (e.symm x)
  have hit : Produces (H □ G) (∑ x, layer x (D x)) (∑ x, pile (t,x) (Q x)) := by
    rw [← partial_sum e,← partial_sum e (fun x => pile (t,x) (Q x))]
    apply Produces.add
    · apply Produces.sum
      intro k _
      simpa [Q] using pay k
    apply Produces.sum
    intro u _
    have h := (f.regular (D (e (.inr u)))).layer G (e (.inr u))
    rw [layer_pile] at h
    simpa [Q,single] using h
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
  have count : Fintype.card V = Fintype.card K * 2+Fintype.card U := by
    rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  have total : (∑ k, (m k+n k)) + (∑ u, single u) < p := by
    rw [← partial_sum e Q] at low
    simpa [Q] using low
  have lone := sum_le_sum (s := univ)
    (f := fun u : U => 2*f.weight (D (e (.inr u))))
    (g := fun u => 8*single u+8+f.near (D (e (.inr u))))
    (fun u _ => by
      have h := f.bounds (D (e (.inr u)))
      unfold weight single
      omega)
  change 2*(∑ x, f.weight (D x)) + 8 ≤ 8*p+6*Fintype.card V+2*Fintype.card U+∑ x, f.near (D x)
  rw [← partial_sum e (fun x => f.weight (D x)),← partial_sum e (fun x => f.near (D x))]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at h lone total ⊢
  omega

end Pebbling.Row.Frame
