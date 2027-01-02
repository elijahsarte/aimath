module

public import Goodman.Core

@[expose] public section
noncomputable section

namespace Goodman

/-- Grinshpan (1995), equations (24)–(29), after removing the factorial prefactor.
    Valid in the interior L ≥ p+2, 1 ≤ k ≤ p; here stated algebraically. -/
theorem grinshpan_rational_step (p k l : ℝ)
    (ha : (l-1)^2-k^2 ≠ 0) (hb : l^2-(k-1)^2 ≠ 0)
    (hc : l^2-(k+1)^2 ≠ 0) (hd : (l+1)^2-k^2 ≠ 0) :
    2*k - k*(l-p)*(l-p-1)/((l-1)^2-k^2) +
      (k-1)*(p+k)*(p+k-1)/(l^2-(k-1)^2) +
      (k+1)*(p-k)*(p-k-1)/(l^2-(k+1)^2) =
      k*(l+p)*(l+p+1)/((l+1)^2-k^2) := by
  field_simp [ha, hb, hc, hd]; ring

/-- Grinshpan's first initial rational identity (page 1201). -/
theorem grinshpan_initial (p k : ℝ)
    (ha : p-k+1 ≠ 0) (hb : p+k+1 ≠ 0)
    (hc : (p+1)^2-k^2 ≠ 0) :
    (k-1)*(p+k)/(p-k+1) + 2*k + (k+1)*(p-k)/(p+k+1) =
      (4*k*p^2+2*k*p)/((p+1)^2-k^2) := by
  field_simp [ha, hb, hc]; ring

/-- A second initial identity, page 1202, equations (17)–(19). -/
theorem grinshpan_second (p k : ℝ)
    (ha : p-k+2 ≠ 0) (hb : p+k+2 ≠ 0)
    (hc : (p+2)^2-k^2 ≠ 0) :
    2*k + (k-1)*(p+k-1)/(p-k+2) + (k+1)*(p-k-1)/(p+k+2) =
      k*(2*p+1)*(2*p+2)/((p+2)^2-k^2) := by
  field_simp [ha, hb, hc]; ring

/-- A generic discrete integration identity: the second difference of a
    double prefix sum recovers its forcing term. Boundary data are explicit. -/
def integrate2 (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a 0
  | n+2 => 2 * integrate2 a (n+1) - integrate2 a n + a (n+1)

theorem integrate2_step (a : ℕ → ℝ) (n : ℕ) :
    integrate2 a (n+2) - 2 * integrate2 a (n+1) + integrate2 a n = a (n+1) := by
  rw [integrate2]
  ring

/-- Uniqueness of the recurrence; no unjustified inference from finite checks. -/
theorem recurrence_unique (a x y : ℕ → ℝ) (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (hx : ∀ n, x (n+2) = 2*x (n+1)-x n+a (n+1))
    (hy : ∀ n, y (n+2) = 2*y (n+1)-y n+a (n+1)) : ∀ n, x n = y n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · exact h0
    rcases n with _ | n
    · exact h1
    rw [hx n, hy n, ih n (by omega), ih (n+1) (by omega)]

end Goodman

end
end
