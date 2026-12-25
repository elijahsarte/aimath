import CrossCornerCredit
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I}
    {t z : I} {r : V} {C : Config (V × I)}

theorem CrossCore.centeredFuel (core : CrossCore H t {z})
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    {a : V} (left : CrossLayers G r a)
    (mass : Fintype.card I*Fintype.card V ≤ ∑ y,C y)
    (bad : ¬ Solvable (G □ H) C (r,t)) :
    ∃ e k, layerCost C z = Fintype.card V+e ∧ 0 < e ∧ 2 ≤ k ∧
      Produces G (fiberAt C z) (pile r k) ∧
      Fintype.card V+2*e ≤ max (Fintype.card V-1+4*k) (7+8*k) ∧
      ((∑ x,C (x,z)) ≤ Fintype.card V-1+4*k ∨
        2*(∑ x,C (x,z)) ≤ C (a,z)+7+8*k) := by
  have big : Fintype.card V < layerCost C z := by simpa using core.loss h large mass bad
  obtain ⟨k,go,cap,center⟩ := left.centered (fiberAt C z)
  have point := sum_le_sum (s := univ) (fun x _ =>
    show 2*((fiberAt C z x+1)/2) ≤ fiberAt C z x+1 by omega)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at point
  change 2*layerCost C z ≤ _ at point
  refine ⟨layerCost C z-Fintype.card V,max k 2,by omega,by omega,by omega,?_,by omega,?_⟩
  swap
  · change (∑ x,fiberAt C z x) ≤ Fintype.card V-1+4*max k 2 ∨
      2*(∑ x,fiberAt C z x) ≤ fiberAt C z a+7+8*max k 2
    rcases center with low|large' <;> omega
  by_cases two : 2 ≤ k
  · rwa [max_eq_left two]
  rw [max_eq_right (by omega)]
  exact h.oddEight large r _ big
end Pebbling
#print axioms Pebbling.CrossCore.centeredFuel
