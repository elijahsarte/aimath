import GatewayProfit

namespace Pebbling.Row.Frame
open SimpleGraph Finset
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

def flat (C : Config I) :=
  if C f.a = 1 ∧ C f.b = 1 ∧ C f.i ≤ 1 ∧ C f.j ≤ 1 then 1 else 0

def profit (C : Config I) :=
  max (max (C f.a/2) (C f.b/2))
    (if (C f.a = 1 ∧ 2 ≤ C f.i) ∨ (C f.b = 1 ∧ 2 ≤ C f.j) then 1 else 0)

theorem prepare (C : Config I) :
    ∃ D, Produces H C D ∧ f.weight C+f.profit C+f.joint D ≤ f.weight D+f.flat C := by
  by_cases big : 2 ≤ C f.a ∨ 2 ≤ C f.b
  · by_cases left : C f.b/2 ≤ C f.a/2
    · obtain ⟨D,go,le⟩ := f.gateway_pay C _ (Or.inl rfl) (by omega)
      refine ⟨D,go,?_⟩
      unfold profit
      split <;> omega
    obtain ⟨D,go,le⟩ := f.gateway_pay C _ (Or.inr rfl) (by omega)
    refine ⟨D,go,?_⟩
    unfold profit
    split <;> omega
  by_cases paid : (C f.a = 1 ∧ 2 ≤ C f.i) ∨ (C f.b = 1 ∧ 2 ≤ C f.j)
  · have pay : ∃ D, Produces H C D ∧ f.weight C+1+f.joint D ≤ f.weight D := by
      rcases paid with h|h
      · exact f.short_pay C _ _ (Or.inl rfl) f.ia f.it h.1 h.2
      exact f.short_pay C _ _ (Or.inr rfl) f.jb f.jt h.1 h.2
    obtain ⟨D,go,le⟩ := pay
    refine ⟨D,go,?_⟩
    unfold profit
    rw [ite_eq_left paid]
    omega
  refine ⟨C,Produces.of_le le_rfl,?_⟩
  unfold profit flat joint
  split_ifs <;> omega

variable [Fintype V] [Fintype I] {r : V} {p : ℕ}
theorem profit_stock (ok : supported G univ)
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    (∑ x, f.weight (fun z => C (x,z))) + (∑ x, f.profit (fun z => C (x,z))) + 4 ≤
      4*p+3*Fintype.card V+∑ x, f.flat (fun z => C (x,z)) := by
  let D (x : V) (l : I) := C (x,l)
  choose E move lim using fun x => f.prepare (D x)
  obtain ⟨Q,next,cost⟩ := f.joint_sweep univ ok E
  have hit := (Produces.sum univ _ _ (fun x _ => (move x).layer G x)).trans next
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
  have le := sum_le_sum (s := univ) fun x _ => lim x
  simp only [sum_add_distrib] at le
  change (∑ x, f.weight (D x)) + (∑ x, f.profit (D x)) + 4 ≤ 4*p+3*Fintype.card V+∑ x, f.flat (D x)
  omega

end Pebbling.Row.Frame
#print axioms Pebbling.Row.Frame.profit_stock
