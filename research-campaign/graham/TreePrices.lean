import Std

/- OpenAI Codex. Sharp price envelope for a dependency path with holes. -/
namespace TreePrices

def saving (k : Nat) := 2^(k+1) - (k+2)

theorem power_bound (k : Nat) : k+2 ≤ 2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem saving_step (k : Nat) : saving (k+1) + 1 = saving k + 2^(k+1) := by
  have := power_bound k
  unfold saving
  rw [Nat.pow_succ 2 (k+1)]
  omega

theorem saving_mono {i j : Nat} (le : i ≤ j) : saving i ≤ saving j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero le]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    specialize ih (by omega)
    have := saving_step j
    have := power_bound j
    omega

theorem envelope {h d holes k m : Nat} (pos : 1 ≤ holes)
    (height : h ≤ d) (occ : h ≤ k+holes)
    (price : m + saving k ≤ 2^h) :
    m + saving (d-holes) ≤ 2^d := by
  induction d with
  | zero =>
    have := saving_mono (show 0-holes ≤ k by omega)
    have : h = 0 := by omega
    subst h
    omega
  | succ d ih =>
    by_cases he : h = d+1
    · have := saving_mono (show d+1-holes ≤ k by omega)
      subst h
      omega
    specialize ih (by omega)
    rw [Nat.pow_succ]
    by_cases hd : d < holes
    · rw [show d+1-holes = d-holes by omega]
      omega
    have := saving_step (d-holes)
    have hx : 2^(d-holes+1) ≤ 2^d :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [show d+1-holes = d-holes+1 by omega]
    omega

theorem linear_saving (k : Nat) : k ≤ saving k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have := saving_step k
    have := power_bound k
    omega

theorem support_price {h d holes k m s n p : Nat} (pos : 1 ≤ holes)
    (height : h ≤ d) (occ : h ≤ k+holes) (price : m + saving k ≤ 2^h)
    (support : s+holes = n) (budget : 2^d+n ≤ p+d+1) :
    m+s ≤ p+1 := by
  have := envelope pos height occ price
  have := linear_saving (d-holes)
  omega

#print axioms envelope
#print axioms support_price
end TreePrices
