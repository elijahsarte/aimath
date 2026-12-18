import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Two divergent spokes and saturation at the last exit. -/
namespace Pebbling.SixOrdinary

theorem divergent {α : Type} (c d : α) (diff : c ≠ d)
    (position : α → ℕ) (left : 0 < position c) (_right : 0 < position d)
    (uniq : ∀ x y, 0 < position x → position x = position y → x = y)
    (fromC : position c ≤ position d) (fromD : position d ≤ position c) : False :=
  diff (uniq c d left (Nat.le_antisymm fromC fromD))

theorem saturate (entries spare cost : ℕ) (stock : spare≤1)
    (packet : 4≤spare+entries) (flow : entries+cost≤3) :
    entries=3 ∧ spare=1 ∧ cost=0 := by omega

theorem trace (pairs joins : ℕ) (budget : pairs≤3)
    (tree : joins+1=pairs) (exitJoin : 1≤joins) :
    joins=1 ∨ joins=2 := by omega

#print axioms divergent
#print axioms saturate
#print axioms trace
end Pebbling.SixOrdinary

namespace Pebbling.SixOrdinary

/-- A cut in the three-output network must close the direct sink and
    remove one transit vertex. -/
theorem threeCut (sources w b g other transit : ℕ)
    (budget : sources+w+b+g+other+transit≤2)
    (direct : 1≤w+b)
    (toBoth : 2≤b+g+transit)
    (reachable : 1≤sources+w+other+transit) :
    b=1 ∧ transit=1 ∧ w=0 ∧ g=0 ∧ sources=0 ∧ other=0 := by omega

theorem fourCut (sources w b g transit : ℕ)
    (budget : sources+w+3*b+g+transit≤3)
    (direct : 1≤w+b)
    (toThree : b=0 → 3≤sources+transit)
    (toG : 1≤sources+g+transit) : False := by omega

#print axioms threeCut
#print axioms fourCut
end Pebbling.SixOrdinary
