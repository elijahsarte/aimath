import CrossCube
import CrossCycleBudget
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I}
    {t z : I} {r : V} {C : Config (V × I)}

structure CrossCore (H : SimpleGraph I) (t : I) (X : Finset I) : Prop where
  keep : t ∈ Xᶜ
  reach : ∀ i ∈ X, ∃ j ∈ Xᶜ, H.Adj i j
  ways : TwoWays (H.induce (Xᶜ : Finset I)) ⟨t,keep⟩

theorem CrossCore.loss {X : Finset I} (core : CrossCore H t X)
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (mass : Fintype.card I*Fintype.card V ≤ ∑ y,C y)
    (bad : ¬ Solvable (G □ H) C (r,t)) :
    X.card*Fintype.card V < ∑ i ∈ X,layerCost C i := by
  let S := Xᶜ
  have pick (i : I) : ∃ j : S, i ∉ S → H.Adj i j.val := by
    by_cases hi : i ∈ S
    · exact ⟨⟨t,core.keep⟩,fun h => (h hi).elim⟩
    obtain ⟨j,hj,edge⟩ := core.reach i (by simpa [S] using hi)
    exact ⟨⟨j,hj⟩,fun _ => edge⟩
  choose g ok using pick
  have enough : Fintype.card S*Fintype.card V + X.card*Fintype.card V ≤ ∑ y,C y := by
    rw [← Nat.add_mul,Fintype.card_coe,card_compl_add_card]
    exact mass
  have b := h.oddBoundEight large r
  have := omitted_layer_cost_of_unsolved G H S g r ⟨t,core.keep⟩ C _ _ enough ok
    (two_ways_product b.one b.two core.ways) bad
  simpa [S] using this

theorem CrossCore.fuel (core : CrossCore H t {z})
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (mass : Fintype.card I*Fintype.card V ≤ ∑ y,C y)
    (bad : ¬ Solvable (G □ H) C (r,t)) :
    ∃ e k, layerCost C z = Fintype.card V+e ∧ 0 < e ∧ 2 ≤ k ∧
      Produces G (fiberAt C z) (pile r k) ∧
      Fintype.card V+2*e ≤ max (Fintype.card V-1+4*k) (7+8*k) := by
  have big : Fintype.card V < layerCost C z := by simpa using core.loss h large mass bad
  obtain ⟨k,go,cap⟩ := h.route r (fiberAt C z)
  have point := sum_le_sum (s := univ) (fun x _ =>
    show 2*((fiberAt C z x+1)/2) ≤ fiberAt C z x+1 by omega)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at point
  change 2*layerCost C z ≤ _ at point
  refine ⟨layerCost C z-Fintype.card V,max k 2,by omega,by omega,by omega,?_,by omega⟩
  by_cases two : 2 ≤ k
  · rwa [max_eq_left two]
  rw [max_eq_right (by omega)]
  exact h.oddEight large r _ big
end Pebbling
#print axioms Pebbling.CrossCore.fuel
