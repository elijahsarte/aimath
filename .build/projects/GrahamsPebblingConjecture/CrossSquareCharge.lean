import CrossPairCorner

namespace Pebbling
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

theorem matched_square_ceiling (D E : Config V) (S : Finset V) (mate : V → V)
    (unique : Set.InjOn mate S) (apart : Disjoint S (S.image mate))
    (missing : ∀ v ∈ S, D v = 0 ∨ E v = 0 ∨ D (mate v) = 0 ∨ E (mate v) = 0) :
    2*(ceilingMass D + ceilingMass E) + S.card ≤
      (∑ x,D x) + (∑ x,E x) + 2*Fintype.card V := by
  let holes (v : V) : ℕ := (if D v = 0 then 1 else 0) + (if E v = 0 then 1 else 0)
  have each (v : V) (hv : v ∈ S) : 1 ≤ holes v + holes (mate v) := by
    rcases missing v hv with h | h | h | h <;> simp [holes,h] <;> omega
  have picked := sum_le_sum each
  rw [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← sum_image unique,
    ← sum_union apart] at picked
  have total := picked.trans (sum_le_sum_of_subset (subset_univ _))
  have rounding := sum_le_sum (s := univ) (fun v _ =>
    show 2*((D v+1)/2) + 2*((E v+1)/2) + holes v ≤ D v+E v+2 by
      dsimp [holes]
      split_ifs <;> omega)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at rounding
  unfold ceilingMass
  omega

theorem matched_square_saving (D E : Config V) (S : Finset V) (mate : V → V)
    (unique : Set.InjOn mate S) (apart : Disjoint S (S.image mate))
    (eight : 8 ≤ S.card)
    (missing : ∀ v ∈ S, D v = 0 ∨ E v = 0 ∨ D (mate v) = 0 ∨ E (mate v) = 0)
    (near : (∑ v,E v) < Fintype.card V) (far : (∑ v,D v) ≤ Fintype.card V + 3) :
    ceilingMass D + ceilingMass E + 3 ≤ 2*Fintype.card V := by
  have := matched_square_ceiling D E S mate unique apart missing
  omega

/-- Seven forced holes already give the same charge after integer rounding. -/
theorem corner_seven_holes (n L M : ℕ)
    (mass : M ≤ 2*n+2) (rounding : 2*L+7 ≤ M+2*n) :
    L+3 ≤ 2*n := by
  omega

theorem matched_square_saving_one_full (D E : Config V) (S : Finset V) (mate : V → V)
    (unique : Set.InjOn mate S) (apart : Disjoint S (S.image mate))
    (eight : 8 ≤ S.card) (openPairs :
      ∀ v ∈ S, ∀ w ∈ S,
        0 < D v → 0 < E v → 0 < E (mate v) →
        0 < D w → 0 < E w → 0 < E (mate w) → v = w)
    (near : (∑ v,E v) < Fintype.card V) (far : (∑ v,D v) ≤ Fintype.card V + 3) :
    ceilingMass D + ceilingMass E + 3 ≤ 2*Fintype.card V := by
  let T := S.filter (fun v => D v = 0 ∨ E v = 0 ∨ E (mate v) = 0)
  have sub : T ⊆ S := filter_subset ..
  have atMost : (S \ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨sv,nv⟩ := mem_sdiff.mp hv
    obtain ⟨sw,nw⟩ := mem_sdiff.mp hw
    simp [T,sv] at nv
    simp [T,sw] at nw
    exact openPairs v sv w sw (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have size := card_sdiff_add_card_eq_card sub
  have disj : Disjoint T (T.image mate) :=
    apart.mono sub (image_subset_image sub)
  have count := matched_square_ceiling D E T mate (unique.mono sub) disj
    (fun v hv => by
      rcases (mem_filter.mp hv).2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h)))
  apply corner_seven_holes _ _ ((∑ v,D v) + ∑ v,E v) <;> omega

/-- Scalar alternatives at order eighteen after the rotated-core savings. -/
theorem cycle_eighteen_corner_budget (e k M Z : ℕ)
    (credits : k ≤ 7) (mass : 18+2*e ≤ M)
    (upper : M ≤ max (17+4*k) (7+8*k))
    (center : M ≤ 17+4*k ∨ 2*M ≤ Z+7+8*k) :
    (k ≤ 4 ∨ (k = 5 ∧ e ≤ 10) ∨ (6 ≤ k ∧ e ≤ 13)) ∨
      (5 ≤ k ∧ e ≤ 18 ∧ 28 ≤ Z) ∨ (6 ≤ k ∧ e ≤ 22 ∧ 48 ≤ Z) := by
  omega

end Pebbling
#print axioms Pebbling.matched_square_ceiling
#print axioms Pebbling.matched_square_saving
#print axioms Pebbling.corner_seven_holes
#print axioms Pebbling.matched_square_saving_one_full
#print axioms Pebbling.cycle_eighteen_corner_budget
