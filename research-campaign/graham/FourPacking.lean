import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Select two disjoint relay interiors and count leftover offers. -/
namespace Pebbling.FourPacking

theorem assign {V : Type*} (a b d : V) (apart : a≠b)
    (left right first second : V → Prop)
    (la : left a) (lb : left b) (rd : right d)
    (fa : first a) (sb : second b) (sd : second d) :
    ∃ u v, u≠v ∧ first u ∧ second v ∧
      ((left u ∧ right v) ∨ (right u ∧ left v)) := by
  by_cases h : a=d
  · exact ⟨a,b,apart,fa,sb,Or.inr ⟨h.symm ▸ rd,lb⟩⟩
  exact ⟨a,d,h,fa,sd,Or.inl ⟨la,rd⟩⟩

#print axioms assign

theorem one_choice {V : Type*} (a b c : V) (apart : a≠b) :
    a≠c ∨ b≠c := by
  by_cases h : a=c
  · exact Or.inr fun hb => apart (h.trans hb.symm)
  exact Or.inl h

theorem row_budget (b d : ℕ) (width : b≤4) (incidence : 6+d≤2*b) :
    3≤b ∧ d≤2 := by omega

theorem spare (a b : ℕ) (eq : a+b=4) (four : 4≤a) : b=0 := by omega

#print axioms one_choice
#print axioms row_budget
#print axioms spare
end Pebbling.FourPacking
