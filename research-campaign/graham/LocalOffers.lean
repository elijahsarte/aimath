import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Global pooling with one assigned destination per relay. -/
namespace Pebbling.LocalOffers

theorem pooled (W H T q : ℕ) (mass : W=2*H+4+T)
    (relay : W ≤ 2*q+2*H) : T+4 ≤ 2*q := by omega

theorem relay (t v : ℕ) :
    t ≤ 2*((t+1-v)/2)+v := by omega

theorem tight (m R b J d q : ℕ) (charge : 2*R+d+2*b=2*m+2+J)
    (excess : d < 2*q) (failure : R+q+2*b ≤ m+2) :
    b=0 ∧ R+q=m+2 ∧ 0<q := by omega

theorem crowded {V : Type*} (a b c x y : V) (ha : a ≠ x) :
    (b ≠ x ∨ c ≠ x) ∨ (a ≠ y ∨ c ≠ y) := by
  by_cases h : c=x
  · by_cases k : a=y
    · exact Or.inr (Or.inr fun l => ha (k.trans (l.symm.trans h)))
    exact Or.inr (Or.inl k)
  exact Or.inl (Or.inr h)

theorem two_first (q H A : ℕ) (small : H≤1) (many : 4≤q)
    (capacity : q ≤ A+2*H) : 2≤A := by omega

#print axioms pooled
#print axioms relay
#print axioms tight
#print axioms crowded
#print axioms two_first
end Pebbling.LocalOffers
