module

public import OverfullConjecture.Basic

@[expose] public section

namespace OverfullConjecture

/-- Fixed-palette deletion criticality, useful before proving the Vizing bridge. -/
def CriticalAt {n : ℕ} (G : Graph n) (k : ℕ) : Prop :=
  ¬ Colorable G k ∧
    ∀ H : Graph n, H.edges ⊂ G.edges → Colorable H k

theorem inside_mono {n : ℕ} {G H : Graph n} (h : H.edges ⊆ G.edges)
    (S : Finset (Fin n)) : inside H S ⊆ inside G S := by
  intro e he
  have hp := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h hp.1, hp.2⟩

theorem overfull_mono {n k : ℕ} {G H : Graph n} (h : H.edges ⊆ G.edges)
    (ho : HasOverfull H k) : HasOverfull G k := by
  obtain ⟨S, hS⟩ := ho
  exact ⟨S, lt_of_lt_of_le hS (Finset.card_le_card (inside_mono h S))⟩

theorem colorable_mono {n k : ℕ} {G H : Graph n} (h : H.edges ⊆ G.edges)
    (hc : Colorable G k) : Colorable H k := by
  obtain ⟨c, proper⟩ := hc
  let lift : (↥H.edges) → (↥G.edges) := fun e => ⟨e.val, h e.property⟩
  refine ⟨fun e => c (lift e), ?_⟩
  intro e f hef ht
  apply proper (lift e) (lift f) _ ht
  intro heq
  apply hef
  exact Subtype.ext (congrArg (fun x : ↥G.edges => x.val) heq)

/-- A critical-core solution is sufficient once existence of a critical core is established. -/
theorem critical_transfer {n k : ℕ} {G H : Graph n}
    (hsub : H.edges ⊆ G.edges) (hc : CriticalAt H k)
    (hcore : CriticalAt H k → HasOverfull H k) : HasOverfull G k :=
  overfull_mono hsub (hcore hc)

/-- Concrete theorem target: choose a minimal noncolorable subgraph at fixed palette. -/
def CriticalCoreExistence : Prop :=
  ∀ (n k : ℕ) (G : Graph n), ¬ Colorable G k →
    ∃ H : Graph n, H.edges ⊆ G.edges ∧ CriticalAt H k

end OverfullConjecture
