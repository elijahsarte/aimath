import CodegreePartner

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem gateway_cover_product
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (F : Finset I) (g : I → I) (outside : t ∉ F)
    (far : ∀ i ∈ F, ¬ H.Adj i t)
    (via : ∀ i ∈ F, H.Adj i (g i) ∧ H.Adj (g i) t)
    (rest : ∀ i ∉ F, i ≠ t → ¬ H.Adj i t →
      ∃ a b, a ≠ b ∧ H.Adj t a ∧ H.Adj t b ∧ H.Adj a i ∧ H.Adj b i)
    (C : Config (V × I))
    (size : (Fintype.card I + (F.image g).card)*p ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  classical
  by_contra fail
  let E := F.filter (fun i => p < layerCost C i)
  have inj : Set.InjOn g E := by
    intro i hi j hj eq
    obtain ⟨fi,ci⟩ := mem_filter.mp hi
    obtain ⟨fj,cj⟩ := mem_filter.mp hj
    by_contra ne
    exact fail (common_gateway ne (via i fi).1 (eq.symm ▸ (via j fj).1)
      (via i fi).2 C (two _ ci) (two _ cj))
  have count : E.card ≤ (F.image g).card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_mono g (filter_subset _ _))
  have cost : (∑ i ∈ F, layerCost C i) ≤ (F.card+(F.image g).card)*p := by
    calc
      _ ≤ ∑ i ∈ F, (p + if p < layerCost C i then p else 0) := by
        apply sum_le_sum
        intro i hi
        have h := gateway_charge base two C fail (via i hi).1 (via i hi).2
        split <;> omega
      _ = (F.card+E.card)*p := by
        rw [sum_add_distrib,← sum_filter]
        simp [E,add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left count _)
  let S := Fᶜ
  have keep (a) (ha : H.Adj a t) : a ∈ S := mem_compl.mpr (fun h => far a h ha)
  have ht : t ∈ S := mem_compl.mpr outside
  let T : S := ⟨t,ht⟩
  have good : TwoWays (H.induce (S : Set I)) T := by
    intro i ne no
    obtain ⟨a,b,ab,ta,tb,ai,bi⟩ := rest i.val (mem_compl.mp i.property)
      (fun h => ne (Subtype.ext h)) no
    exact ⟨⟨a,keep a ta.symm⟩,⟨b,keep b tb.symm⟩,fun h => ab (congrArg Subtype.val h),
      ta,tb,ai,bi⟩
  have route (i : I) : ∃ a : S, i ∉ S → H.Adj i a.val := by
    by_cases hi : i ∈ S
    · exact ⟨T,fun h => (h hi).elim⟩
    have fi : i ∈ F := by simpa [S] using hi
    exact ⟨⟨g i,keep _ (via i fi).2⟩,fun _ => (via i fi).1⟩
  choose f reach using route
  have total : Fintype.card S*p + (F.card+(F.image g).card)*p ≤ ∑ y, C y := by
    rw [Fintype.card_coe,← Nat.add_mul,← add_assoc,show S.card+F.card = Fintype.card I
      from card_compl_add_card F]
    exact size
  have high := omitted_layer_cost_of_unsolved G H S f r T C _ _ total reach
    (two_ways_product base two good) fail
  rw [show Sᶜ = F from compl_compl F] at high
  exact (not_le_of_gt high) cost

end Pebbling
#print axioms Pebbling.gateway_cover_product
