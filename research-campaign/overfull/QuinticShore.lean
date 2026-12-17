import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Numerical part of the strict overfull shore test at order 13.
D counts global missing degrees, d counts missing degrees on the even side,
c counts crossing edges. The graph handshake identities are hypotheses. -/
namespace OverfullResearch.QuinticShore

theorem test (s D d c e : ℕ) (inside : d ≤ D)
    (handshake : 2*e+c+(D-d)=5*(2*s+1)) :
    5*s < e ↔ D+c ≤ d+3 := by omega

theorem cut_budget (s D d c e : ℕ) (inside : d ≤ D) (global : 5 ≤ D)
    (handshake : 2*e+c+(D-d)=5*(2*s+1)) (over : 5*s < e) :
    c ≤ 3 ∧ c+2 ≤ d := by omega

theorem components (a b : ℕ) (size : a+b=13) (ha : 6≤a) (hb : 6≤b)
    (order : a≤b) : a=6 ∧ b=7 := by omega

theorem split (a b x y : ℕ) (odd : (a+b)%2=1)
    (smallA : a≤6 → x≤5*(a/2)) (smallB : b≤6 → y≤5*(b/2))
    (capA : 2*x≤5*a)
    (over : 5*((a+b)/2)<x+y) (six : a≤6) (seven : b≤7) :
    b=7 ∧ 15<y := by
  have h : a/2 + b/2 ≤ (a+b)/2 := by omega
  omega

#print axioms test
#print axioms cut_budget
#print axioms components
#print axioms split
end OverfullResearch.QuinticShore
