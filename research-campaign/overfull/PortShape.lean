import Init

/- OpenAI Codex. Degree and counting implications of port_shape.md. -/
namespace Overfull.PortShape

theorem uniqueException (k cut slack du dv : Nat)
    (small : cut ≤ k)
    (budget : k + cut ≤ du + dv + slack)
    (first : du + slack < cut) :
    cut + 1 ≤ dv := by omega

theorem excess (edges ports cap missing slack c degree : Nat)
    (edgeSum : edges + missing + slack = cap)
    (portSum : ports + degree = c + missing) :
    edges + ports > cap ↔ degree + slack < c := by omega

theorem shortSet (k c gap unused absent : Nat)
    (portBudget : c ≤ k)
    (violated : 2*k + gap + 2*(unused+absent) ≤ 2*c) :
    c=k ∧ gap=0 ∧ unused=0 ∧ absent=0 := by omega

theorem repeatCharge (edges ports half : Nat)
    (matching : 2*edges + ports ≤ 2*half) :
    edges + ports ≤ half + ports/2 := by omega

theorem oneRepeat (cut degree slack : Nat)
    (small : cut ≤ 5)
    (minimum : 3 ≤ degree)
    (loose : 0 < slack)
    (bad : degree + slack < cut) :
    cut=5 ∧ degree=3 ∧ slack=1 := by omega

theorem slackIdentity (inner cross ports deficiency half shore rest : Nat)
    (handshake : 2*half = 2*inner+cross+ports+deficiency)
    (partition : inner+cross+shore = half+rest) :
    inner+ports+rest+deficiency = half+shore := by omega

#print axioms slackIdentity
#print axioms uniqueException
#print axioms excess
#print axioms shortSet
#print axioms repeatCharge
#print axioms oneRepeat
end Overfull.PortShape
