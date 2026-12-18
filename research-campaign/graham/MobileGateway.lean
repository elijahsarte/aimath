import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Charge an assigned gateway once, after frozen transfers. -/
namespace Pebbling.MobileGateway

theorem adjustment (s t b z : ℕ) (maxStock : s+t≤3) (oddStock : s≠2)
    (block : b=(s+t)/2) (vacant : s+t=0 → z=1) :
    1+b ≤ (s+1)/2+t+z := by omega

theorem spare_budget (N T Z P Q D : ℕ) (many : T+4≤2*N)
    (slack : D+2*Z+2*P≤T) (discard : N≤Q+P+1) :
    D+2*Z < 2*Q := by omega

theorem landing (a b E H h : ℕ) (orig : a+b=3)
    (many : H+2≤E) (fold : 5+E+(1-a)≤h) :
    a+2*(2-a)+6≤h+2 := by omega

#print axioms adjustment
#print axioms spare_budget
#print axioms landing
end Pebbling.MobileGateway
