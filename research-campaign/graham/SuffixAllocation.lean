import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Allocation of five far pairs to the last two suffixes.
ab, ac, bc count pairs with the indicated two available gateways. -/
namespace Pebbling.SuffixAllocation

/-- To supply a and b once each, leaving a triple for c, all ab rows
must be among those two. Each of a and b needs a supplier. -/
theorem reserve (ab ac bc : ℕ) (mass : ab+ac+bc=5)
    (ha : 0<ab+ac) (hb : 0<ab+bc) (hc : 3≤ac+bc) :
    ∃ i j : ℕ, i+j=ab ∧ i≤1 ∧ j≤1 ∧ 1-i≤ac ∧ 1-j≤bc ∧
      ac-(1-i)+(bc-(1-j))=3 := by
  by_cases h : ab=0
  · exact ⟨0,0,by omega⟩
  by_cases k : ab=2
  · exact ⟨1,1,by omega⟩
  by_cases m : ac=0
  · exact ⟨1,0,by omega⟩
  exact ⟨0,1,by omega⟩

/-- With a spare at u, three rows via u and one via v suffice.
With a spare at x the selected pair goes vertically first, then
three other rows via u and one via v suffice. -/
def Feasible (uv uw vw : ℕ) : Prop :=
  ∃ i j : ℕ, i+j≤uv ∧ 3≤uw+i ∧ 1≤vw+j

theorem allocate (uv uw vw : ℕ) (mass : 4≤uv+uw+vw)
    (hu : 3≤uv+uw) (hv : 1≤uv+vw) : Feasible uv uw vw := by
  unfold Feasible
  exact ⟨3-uw,1-vw,by omega⟩

/-- ta,tb,tx count occupied target sites. da,db indicate dirty suffixes.
The selected row at x is ab if i=1 and ac if i=0. -/
theorem duplicate (ab ac bc i ta tb tx da db : ℕ)
    (mass : ab+ac+bc=5) (order : bc≤ac ∧ ac≤ab)
    (few : ac+bc≤2)
    (chosen : i≤1 ∧ i≤ab ∧ 1-i≤ac)
    (bits : ta≤1 ∧ tb≤1 ∧ tx≤1 ∧ da≤1 ∧ db≤1)
    (cost : 3-ta-tb-tx+da+db≤2)
    (five : (ab+ac=5 → ta=0) ∧ (ab+bc=5 → tb=0))
    (spare : ta+tx≤1) :
    (da=0 ∧ ((ta=1 ∧ Feasible ab ac bc) ∨
      (tx=1 ∧ Feasible (ab-i) (ac-(1-i)) bc))) ∨
    (db=0 ∧ tb=1 ∧ Feasible ab bc ac) := by
  by_cases t : tb=1 ∧ db=0
  · exact Or.inr ⟨t.2,t.1,allocate _ _ _ (by omega) (by omega) (by omega)⟩
  left
  refine ⟨by omega,?_⟩
  by_cases a : ta=1
  · exact Or.inl ⟨a,allocate _ _ _ (by omega) (by omega) (by omega)⟩
  exact Or.inr ⟨by omega,allocate _ _ _ (by omega) (by omega) (by omega)⟩

theorem constant_rows (da db : ℕ) (cost : da+db≤1) :
    (da=0 ∨ db=0) ∧ Feasible 4 0 0 := by
  exact ⟨by omega,allocate _ _ _ (by decide) (by decide) (by decide)⟩

#print axioms reserve
#print axioms allocate
#print axioms duplicate
#print axioms constant_rows

/-- Whichever exit the bypass reaches, reserve three rows for another
exit and complete the bypass with one more pebble at its own exit. -/
def AnyEnd (ab ac bc : ℕ) : Prop :=
  (Feasible ab bc ac ∨ Feasible ac bc ab) ∧
  (Feasible ab ac bc ∨ Feasible bc ac ab) ∧
  (Feasible ac ab bc ∨ Feasible bc ab ac)

theorem choose_source (ab ac bc : ℕ) (mass : ab+ac+bc=5)
    (order : bc≤ac ∧ ac≤ab) (nonempty : 0<ac+bc) :
    ∃ i : ℕ, i≤1 ∧ i≤ab ∧ 1-i≤ac ∧ AnyEnd (ab-i) (ac-(1-i)) bc := by
  have aux (x y z : ℕ) (h : x+y+z=4) (pos : 0<x ∧ 0<y)
      (cond : x+z≥3 ∨ y+z≥3) (high : x+y≥3) : AnyEnd x y z := by
    unfold AnyEnd
    refine ⟨?_, Or.inl (allocate _ _ _ (by omega) (by omega) (by omega)),
      Or.inl (allocate _ _ _ (by omega) (by omega) (by omega))⟩
    rcases cond with k|k
    · exact Or.inl (allocate _ _ _ (by omega) (by omega) (by omega))
    · exact Or.inr (allocate _ _ _ (by omega) (by omega) (by omega))
  by_cases t : ab=3 ∧ bc=0
  · exact ⟨0,by omega,by omega,by omega,aux _ _ _ (by omega) (by omega) (by omega) (by omega)⟩
  exact ⟨1,by omega,by omega,by omega,aux _ _ _ (by omega) (by omega) (by omega) (by omega)⟩

#print axioms choose_source
end Pebbling.SuffixAllocation
