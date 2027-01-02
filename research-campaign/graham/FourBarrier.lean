import Init

/- OpenAI Codex. Three pair moves and one occupied blocker J. -/
namespace Pebbling.FourBarrier

theorem exactLoss (i j z a b c other : Nat)
    (cut : 2 ≤ i+j+z)
    (moves : 2*i≤a ∧ 2*j≤b+1 ∧ 2*z≤c)
    (budget : a+b+c+other ≤ i+j+z+1) :
    i+j+z=2 ∧ a=2*i ∧ b+1=2*j ∧ c=2*z ∧ other=0 ∧
    ((j=2 ∧ b=3 ∧ i+z=0) ∨ (j=1 ∧ b=1 ∧ i+z=1)) := by omega

theorem depleted (n m s t : Nat) (mass : n+m=4)
    (spares : 1≤s+t) : 2≤(n+s)/2+(m+t)/2 := by omega

theorem liftZ (spare : Nat) (binary : spare≤1) :
    2 ≤ spare+2/2+(1+(1-spare))/2 := by omega

theorem repeated : (2+1+1)/2=2 ∧ (3+1)/2=2 ∧ 1+2/2=2 := by decide

#print axioms exactLoss
#print axioms depleted
#print axioms liftZ
#print axioms repeated
end Pebbling.FourBarrier
