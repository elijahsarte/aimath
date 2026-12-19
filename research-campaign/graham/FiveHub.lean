import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Cut capacity and exhaustion of a directed triangle. -/
namespace Pebbling.FiveHub

theorem cut (injections transit sinks : ℕ)
    (small : injections+transit+3*sinks≤5)
    (connected : transit=0 → (injections≥6 ∨ sinks≥2))
    (paths : sinks≤2 → injections≥2*(2-sinks)) :
    injections=4 ∧ transit=1 ∧ sinks=0 := by omega

theorem mutualSpokes {α : Type} (x y z a b c : α)
    (xz : x≠z) (yz : y≠z)
    (first : a=y) (second : b=x)
    (third : (a=c ∨ a=z) ∨ (b=c ∨ b=z))
    (noY : a=c → a≠y) (noX : b=c → b≠x) : False := by
  rcases third with (h|h)|(h|h)
  · exact noY h first
  · exact yz (first.symm.trans h)
  · exact noX h second
  · exact xz (second.symm.trans h)

theorem forbidden (joins leaves : ℕ)
    (budget : leaves≤3) (tree : joins+1=leaves)
    (exit : 3≤joins) : False := by omega

#print axioms cut
#print axioms mutualSpokes
#print axioms forbidden
end Pebbling.FiveHub
