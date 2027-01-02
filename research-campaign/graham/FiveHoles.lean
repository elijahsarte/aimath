import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Counting reductions with six pair tokens. -/
namespace Pebbling.FiveHoles

theorem unique_rare (a b c : ℕ) (mass : a+b+c=12)
    (cap : a≤6 ∧ b≤6 ∧ c≤6) (single : a≤1) :
    5≤b ∧ 5≤c := by omega

theorem reserve (u p overlap : ℕ) (few : u≤2) (one : p≤1) :
    3≤6-(u+p-overlap) := by omega

theorem extra (n : ℕ) (two : 3≤n) :
    2≤(2*n+1-2)/2 := by omega

theorem live (j F : ℕ) (total : F+j=6) (few : j≤2) :
    3<2*F ∧ 4≤F := by omega

theorem split (n : ℕ) (two : 2≤n) :
    2≤(2*(n-1)+1+1)/2 := by omega

#print axioms unique_rare
#print axioms reserve
#print axioms extra
#print axioms live
#print axioms split
end Pebbling.FiveHoles
