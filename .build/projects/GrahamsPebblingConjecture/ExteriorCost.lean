import GatewayCharge
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem exterior_cost (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (X : Finset I)
    (via : ∀ i ∈ X, ¬ H.Adj i t → ∃ w ∈ X, H.Adj i w ∧ H.Adj w t)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    (∑ i ∈ X,layerCost C i) ≤ X.card*p := by
  let E := X.filter (fun i => p < layerCost C i)
  have heavy (i) (hi : i ∈ E) := (mem_filter.mp hi).2
  have far (i) (hi : i ∈ E) : ¬ H.Adj i t := by
    intro edge
    have double := (two (fiberAt C i) (heavy i hi)).layer H i
    rw [layer_pile] at double
    have avail : layer i (fiberAt C i) ≤ C := by
      rintro ⟨v,j⟩
      by_cases e : j = i <;> simp [layer,fiberAt,e]
    exact fail (((Produces.of_le avail).trans double).trans
      (Produces.move (boxProd_adj_right.mpr edge)))
  have pick (i : I) : ∃ w, i ∈ E → w ∈ X ∧ H.Adj i w ∧ H.Adj w t := by
    by_cases hi : i ∈ E
    · obtain ⟨w,hw,h⟩ := via i (mem_filter.mp hi).1 (far i hi)
      exact ⟨w,fun _ => ⟨hw,h⟩⟩
    exact ⟨t,fun h => (hi h).elim⟩
  choose g ok using pick
  have unique (i) (hi : i ∈ E) (j) (hj : j ∈ E)
      (_ : p < layerCost C i) (_ : p < layerCost C j) (e : g i = g j) : i = j := by
    by_contra ne
    exact fail (common_gateway ne (ok i hi).2.1 (e.symm ▸ (ok j hj).2.1) (ok i hi).2.2
      C (two _ (heavy i hi)) (two _ (heavy j hj)))
  have paid := charged_sum E (layerCost C) g
    (fun i hi h => far _ h (ok i hi).2.2) unique
    (fun i hi => gateway_charge base two C fail (ok i hi).2.1 (ok i hi).2.2)
  let A := E ∪ E.image g
  have bound : (∑ i ∈ A,layerCost C i) ≤ A.card*p := by
    simpa only [A,filter_true_of_mem heavy] using paid
  have sub : A ⊆ X := union_subset (filter_subset _ _)
    (image_subset_iff.mpr fun i hi => (ok i hi).1)
  have rest := sum_le_sum (s := X \ A) (f := layerCost C) (g := fun _ => p)
    (fun i h => le_of_not_gt fun big => (mem_sdiff.mp h).2
      (mem_union_left _ (show i ∈ E from mem_filter.mpr ⟨(mem_sdiff.mp h).1,big⟩)))
  rw [sum_const,smul_eq_mul] at rest
  rw [← sum_sdiff (f := layerCost C) sub]
  exact (Nat.add_le_add rest bound).trans (by rw [← Nat.add_mul,card_sdiff_add_card_eq_card sub])

end Pebbling
#print axioms Pebbling.exterior_cost
