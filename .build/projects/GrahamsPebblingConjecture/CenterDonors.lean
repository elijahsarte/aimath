import PrismCenter

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} {H : SimpleGraph I} {C : Config (V × I)} {r : V} {d : ℕ}

def TwoSeed (G : SimpleGraph V) (r : V) (d : ℕ) : Prop :=
  ∀ T D : Config V, Fintype.card V + d < ∑ x, (D x + 1) / 2 →
    d + 2 ≤ ∑ x, T x →
    Solvable (withClique G Bool) (prismStock T D) (r,false)

theorem two_donors_into
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (seed : TwoSeed G r d)
    {a b s : I} (as' : H.Adj a s) (bs : H.Adj b s) (ab : a ≠ b)
    (ea : Fintype.card V + d < layerCost C a)
    (eb : Fintype.card V + d < layerCost C b) :
    Solvable (G □ H) (layer a (fiberAt C a) + layer b (fiberAt C b)) (r,s) := by
  by_cases double : Produces G (fiberAt C b) (pile r 2)
  · have route := double.layer H b
    rw [layer_pile] at route
    exact ((Produces.of_le (show layer b (fiberAt C b) ≤
      layer a (fiberAt C a) + layer b (fiberAt C b) from fun _ => Nat.le_add_left ..)).trans
      route).trans (Produces.move (boxProd_adj_right.mpr bs))
  have large : Fintype.card V + d < ∑ x, fiberAt C b x :=
    eb.trans_le (sum_le_sum fun x _ => by simp only [fiberAt]; omega)
  have empty := expensive_empty base (fiberAt C b) large double
  change C (r,b) = 0 at empty
  have ineq (x : V) : (C (x,b) + 1) / 2 + (if x = r then 1 else 0) ≤ C (x,b) / 2 + 1 := by
    split <;> grind
  have count := sum_le_sum (s := univ) (fun x _ => ineq x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,smul_eq_mul,mul_one,
    card_univ] at count
  unfold layerCost at eb
  have good := seed (fun x => C (x,b) / 2) (fiberAt C a) ea (by omega)
  let D := layer a (fiberAt C a) + layer b (fiberAt C b)
  have stockA : fiberAt D a = fiberAt C a := by
    ext x
    simp [D,fiberAt,layer,ab]
  have stockB : (fun x => D (x,b) / 2) = fun x => C (x,b) / 2 := by
    ext x
    simp [D,fiberAt,layer,ab.symm]
  have send := shift_to_center G D bs ab
  rw [stockA,stockB] at send
  exact send.trans (edge_prism_lift as' good)

theorem four_donors_solve
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (seed : TwoSeed G r d)
    {s t : I} (edge : H.Adj s t) (A : Finset I) (many : 4 ≤ A.card)
    (reach : ∀ i ∈ A, H.Adj i s)
    (expensive : ∀ i ∈ A, Fintype.card V + d < layerCost C i) :
    Solvable (G □ H) C (r,t) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (A.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((A.erase a).erase b).card by
    rw [card_erase_of_mem hb,card_erase_of_mem ha]; omega)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (((A.erase a).erase b).erase c).card by
    rw [card_erase_of_mem hc,card_erase_of_mem hb,card_erase_of_mem ha]; omega)
  simp only [mem_erase] at he hc hb
  have x := two_donors_into base seed (reach a ha) (reach b hb.2) hb.1.symm
    (expensive a ha) (expensive b hb.2)
  have y := two_donors_into base seed (reach c hc.2.2) (reach e he.2.2.2) he.1.symm
    (expensive c hc.2.2) (expensive e he.2.2.2)
  have pair := x.add y
  rw [unit_pair] at pair
  apply Produces.trans _ (Produces.move (boxProd_adj_right.mpr edge))
  apply Produces.trans _ pair
  apply Produces.of_le
  intro ⟨v,i⟩
  simp only [Pi.add_apply,layer,fiberAt]
  split_ifs <;> grind

end Pebbling
#print axioms Pebbling.four_donors_solve
