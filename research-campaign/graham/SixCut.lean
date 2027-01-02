import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Last marked vertex and cost of crossing a cut. -/
namespace Pebbling.SixCut

theorem last {α : Type} (c d h k m : α) (diff : c ≠ d)
    (seen : m=c ∨ m=d ∨ m=h ∨ m=k) :
    (m=h ∧ m≠c) ∨ (m=k ∧ m≠d) ∨
    ((m=c ∨ m=d) ∧ (m≠h ∨ m≠k)) := by
  by_cases a : m=h
  · by_cases b : m=c
    · by_cases t : m=k
      · exact Or.inr (Or.inl ⟨t, (by rw [b]; exact diff)⟩)
      · exact Or.inr (Or.inr ⟨Or.inl b, Or.inr t⟩)
    · exact Or.inl ⟨a,b⟩
  · by_cases b : m=d
    · exact Or.inr (Or.inr ⟨Or.inr b, Or.inl a⟩)
    · rcases seen with e|e|e|e
      · exact Or.inr (Or.inr ⟨Or.inl e, Or.inl a⟩)
      · exact (b e).elim
      · exact (a e).elim
      · exact Or.inr (Or.inl ⟨e,b⟩)

theorem outside (units rest : ℕ) (positive : 0<units)
    (budget : 2*units+rest≤3) : units=1 ∧ rest≤1 := by omega

#print axioms last
#print axioms outside
end Pebbling.SixCut
