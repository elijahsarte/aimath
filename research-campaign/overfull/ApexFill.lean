import Init

namespace Overfull.ApexFill

-- i is k times the intersection size. a and b are twice
-- the internal counts in the two odd differences.
theorem evenImpossible (p q a b i : Nat)
    (tight : a+b+2*i ≤ p+q)
    (deficient : p+q+2 ≤ a+b+2*i) : False := by omega

theorem unionTight (p q inter union capInter capUnion : Nat)
    (tight : p+q=capInter+capUnion)
    (cross : p+q ≤ inter+union)
    (hi : inter ≤ capInter) (hu : union ≤ capUnion) :
    union=capUnion ∧ inter=capInter := by omega

theorem outside (cut k insideD outsideD : Nat)
    (tight : cut+insideD=k)
    (odd : k ≤ cut+outsideD)
    (deficit : 0 < insideD) : 0 < outsideD := by omega

theorem addEdge (e halfCap : Nat) (slack : 2*e < 2*halfCap) :
    2*(e+1) ≤ 2*halfCap := by omega

#print axioms evenImpossible
#print axioms unionTight
#print axioms outside
#print axioms addEdge
end Overfull.ApexFill
