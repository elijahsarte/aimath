import Init

/- OpenAI Codex. Select reverse paths with different transits. -/
namespace Pebbling.FourSpread

theorem choose {α : Type} (a c d : α) (second : c ≠ d) :
    (a ≠ d) ∨ (a = d ∧ a ≠ c) := by
  by_cases h : a = d
  · exact Or.inr ⟨h, fun g => second (g.symm.trans h)⟩
  · exact Or.inl h

theorem slots (x y live : Nat) (mass : x+y+live=4)
    (sparse : live≤1) : 0<y ∨ (x=3 ∧ live=1) ∨ x=4 := by omega

theorem receipts (direct : Nat) (h : direct ≤ 1) :
    3 ≤ direct + (5-direct+1)/2 ∧ 3 ≤ 1+(3+1)/2 := by omega

#print axioms choose
#print axioms slots
#print axioms receipts
end Pebbling.FourSpread
