import Lean

/- OpenAI Codex. The seven blocks in the directional witness, with
multiplicities 3,11,1,3,3,1,1. Only blocks zero, two and five vary. -/
namespace Hadamard
theorem direction52 (x y z u v : Nat)
    (hx : x = 25 ∨ x = 49) (hy : y = 25 ∨ y = 49)
    (hz : z = 25 ∨ z = 49) (hu : u = 25 ∨ u = 49)
    (hv : v = 9 ∨ v = 25) :
    x + y + z + 11 + u + 3 + 3 + v + 121 ≠ 303 := by
  omega
#print axioms direction52
end Hadamard
