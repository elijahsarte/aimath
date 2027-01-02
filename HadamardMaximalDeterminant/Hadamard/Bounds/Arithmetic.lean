module

public import Hadamard.Core
@[expose] public section

namespace Hadamard

-- Exact squared bounds from the literature; the analytic inequalities are separate goals.
def hadamardSq (n : ℕ) : ℕ := n^n
def barbaSq (n : ℕ) : ℕ := (2*n-1)*(n-1)^(n-1)
def ewSq (n : ℕ) : ℕ := 4*(n-1)^2*(n-2)^(n-2)

def UniversalSqBound (n b : ℕ) : Prop := ∀ A : ZMatrix n, IsSign A → score A ^ 2 ≤ b

def HadamardUpperGoal : Prop := ∀ n, UniversalSqBound n (hadamardSq n)
def BarbaUpperGoal : Prop := ∀ n, n % 2 = 1 → UniversalSqBound n (barbaSq n)
def EWUpperGoal : Prop := ∀ n, n % 4 = 2 → UniversalSqBound n (ewSq n)

theorem square_mod_four (x : ℤ) : x*x % 4 = 0 ∨ x*x % 4 = 1 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have he : x*x % 4 = ((x % 4)*(x % 4)) % 4 := Int.mul_emod x x 4
  rw [he]
  rcases h with h | h | h | h <;> norm_num [h]

theorem odd_barba_square_obstruction (n : ℤ) (hn : n % 4 = 3) :
    ¬ ∃ x : ℤ, x*x = 2*n-1 := by
  rintro ⟨x,hx⟩
  have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  have hs : x*x % 8 = ((x % 8)*(x % 8)) % 8 := Int.mul_emod x x 8
  have ht : x*x % 8 = 5 := by rw [hx]; omega
  rw [hs] at ht
  rcases hr with h | h | h | h | h | h | h | h <;> norm_num [h] at ht

-- The balanced two-block EW objective is maximized at equal sizes.
theorem balanced_two_blocks (m b k : ℝ) :
    (m+b*k)*(m+b*(2*m-k)) ≤ (m+b*m)^2 := by
  have hs := sq_nonneg (b*(k-m))
  nlinarith only [hs]

-- A scalar Schur complement improvement; lifting to arbitrary PSD blocks remains open here.
theorem schur_two_by_two (n c : ℝ) (hc : 1 ≤ |c|) : n*n-c*c ≤ n*n-1 := by
  have hc' : 1 ≤ c*c := by
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h] at hc
      nlinarith
    · rw [abs_of_nonpos h] at hc
      nlinarith
  linarith

end Hadamard
