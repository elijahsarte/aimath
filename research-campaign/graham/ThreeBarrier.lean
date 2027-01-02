import Init

/- OpenAI Codex. Scalar steps in the concentrated three-pair case. -/
namespace Graham.ThreeBarrier

theorem fourthHorizontal (inputs receipts spent : Nat)
    (volume : 4 ≤ inputs) (balance : inputs ≤ 2*receipts + spent)
    (depletion : spent ≤ 1) : 2 ≤ receipts := by omega

theorem doubleLift (x z : Nat) (complement : x+z=1) :
    z+(x+x)/2+((2-x)+x)/2=2 ∧ 1+(2-x)+x=3 := by omega

theorem farLift (receipts spare live : Nat)
    (r : receipts ≥ 3) (s : spare ≥ 1) (l : live ≥ 2) :
    2 ≤ ((receipts+spare)/2+live)/2 := by omega

#print axioms fourthHorizontal
#print axioms doubleLift
#print axioms farLift
end Graham.ThreeBarrier
