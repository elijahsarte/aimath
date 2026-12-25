import Pebbling

namespace Pebbling
open SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

theorem step_with_deficit {A B C : Config V} (step : Step G A B)
    (x : V) (q : ℕ) (small : q ≤ 2) (bound : A ≤ C + pile x q) :
    ∃ D, Moves G C D ∧
      (B ≤ D + pile x q ∨ ∃ y, B ≤ D + pile y 1) := by
  cases step with
  | @move R u v edge =>
    by_cases fuel : 2 ≤ C u
    · let S := C - pile u 2
      have eq : S + pile u 2 = C := by
        funext i
        change C i - pile u 2 i + pile u 2 i = C i
        apply Nat.sub_add_cancel
        by_cases hi : i = u <;> simp [pile,hi,fuel]
      refine ⟨S + pile v 1, ?_, Or.inl ?_⟩
      · rw [← eq]
        exact Relation.ReflTransGen.single (Step.move S edge)
      · intro i
        have b := bound i
        have e := congrFun eq i
        simp only [Pi.add_apply] at b e ⊢
        omega
    · have ux : u = x := by
        by_contra ne
        have h := bound u
        simp [pile,ne] at h
        omega
      refine ⟨C, .refl, Or.inr ⟨v, ?_⟩⟩
      subst x
      intro i
      have h := bound i
      by_cases hi : i = u <;> simp [pile,hi,Pi.add_apply] at h ⊢ <;> omega

theorem moves_with_deficit {A B : Config V} (moves : Moves G A B)
    {C : Config V} (x : V) (q : ℕ) (small : q ≤ 2) (bound : A ≤ C + pile x q) :
    ∃ D, Moves G C D ∧ (B ≤ D + pile x q ∨ ∃ y, B ≤ D + pile y 1) := by
  induction moves with
  | refl => exact ⟨C,.refl,Or.inl bound⟩
  | tail _ step ih =>
    obtain ⟨D,go,current⟩ := ih
    rcases current with same | ⟨y,one⟩
    · obtain ⟨E,next,remaining⟩ := step_with_deficit step x q small same
      exact ⟨E,go.trans next,remaining⟩
    · obtain ⟨E,next,remaining⟩ := step_with_deficit step y 1 (by decide) one
      exact ⟨E,go.trans next,Or.inr (remaining.elim (fun h => ⟨y,h⟩) id)⟩

theorem reserve_pair_off_root {C : Config V} {x r : V} {k : ℕ}
    (away : r ≠ x) (hit : Produces G (C + pile x 2) (pile r (k+1))) :
    Produces G C (pile r k) := by
  obtain ⟨R,go⟩ := hit
  obtain ⟨D,reach,cap⟩ := moves_with_deficit go x 2 (by decide) (le_refl _)
  have mass : k ≤ D r := by
    rcases cap with same | ⟨y,one⟩
    · have h := same r
      simp [pile,away] at h
      omega
    · have h := one r
      by_cases e : r = y
      · subst y
        simp [pile] at h
        omega
      · simp [pile,e] at h
        omega
  have dom : pile r k ≤ D := by
    intro i
    by_cases e : i = r
    · subst i; simpa [pile] using mass
    · simp [pile,e]
  exact (show Produces G C D from ⟨0,by simpa using reach⟩).trans (Produces.of_le dom)

end Pebbling
#print axioms Pebbling.step_with_deficit
#print axioms Pebbling.moves_with_deficit
#print axioms Pebbling.reserve_pair_off_root
