import PentagonSlope
namespace Pebbling
open Finset SimpleGraph

def slopeSaving (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 4*slopeSaving d j+d+2*j

theorem slope_closed (d j : ℕ) :
    9*slopeSaving d j+6*j+(3*d+2) = (3*d+2)*4^j := by
  induction j with
  | zero => simp [slopeSaving]
  | succ j ih =>
    rw [slopeSaving,pow_succ,← Nat.mul_assoc,← ih]
    omega

variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p d j : ℕ}
    [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]

theorem slope_net (h : PentagonSlope H t p (d+2*j)) (f : Row.Frame G r) :
    let P := 4*(p+slopeSaving d j)+4*Fintype.card I-3-slopeSaving d (j+1)
    PentagonSlope (G □ H) (r,t) P (d+2*(j+1)) ∧
    (∀ C : Config (V × I), P < ceilingMass C → Produces (G □ H) C (pile (r,t) 2)) := by
  have eq : 4*(p+slopeSaving d j)+4*Fintype.card I-3-slopeSaving d (j+1) =
      4*p+4*Fintype.card I-(d+2*j+3) := by rw [slopeSaving]; omega
  simp only [eq,show d+2*(j+1) = d+2*j+2 by omega]
  exact h.step f
end Pebbling
#print axioms Pebbling.slope_closed
#print axioms Pebbling.slope_net
