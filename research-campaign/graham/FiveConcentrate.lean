import Init

/- OpenAI Codex. Arithmetic of the extra receipt and concentration. -/
namespace Pebbling.FiveConcentrate

theorem occupiedImpossible (x y w : Nat)
    (single : x≤1 ∧ y≤1 ∧ w≤1) (allFive : x+y+w=5) : False := by omega

theorem heavy (x y p : Nat) (mass : x+y+p=5) (one : p≤1)
    (order : y≤x) (noBoth : x=0 ∨ y=0) :
    y=0 ∧ (x=4 ∧ p=1 ∨ x=5 ∧ p=0) := by omega

theorem rounded (a b : Nat) :
    (a+b+1)/2 ≤ (a+1)/2 + (b+1)/2 := by omega

theorem throughTwoLevels (receipts outputs : Nat)
    (first : (5+1)/2 ≤ receipts)
    (second : (receipts+1)/2 ≤ outputs) : 2 ≤ outputs := by omega

#print axioms occupiedImpossible
#print axioms heavy
#print axioms rounded
#print axioms throughTwoLevels
end Pebbling.FiveConcentrate
