module

public import Hadamard.Bounds.Arithmetic
@[expose] public section

namespace Hadamard

-- Determinant of Ehlich's block template, not yet a bound for arbitrary Gram matrices.
def blockModel (n : ℕ) (sizes : List ℕ) : ℚ :=
  ((n : ℚ)-3)^ (n-sizes.length) *
  ((sizes.map (fun k => (n : ℚ)-3+4*k)).prod) *
  (1 - (sizes.map (fun k => (k : ℚ)/((n : ℚ)-3+4*k))).sum)

-- Order 23 has the balanced six-block partition 4,4,4,4,4,3.
theorem block23_value : blockModel 23 [4,4,4,4,4,3] = 2^44 * 3^2 * 5^12 * 675^2 * 505 := by
  norm_num [blockModel]

-- Reduction of a candidate upper bound to a squared integer comparison.
theorem bound_to_record {x : ℕ} (h : x^2 ≤ (2779447296000000 : ℕ)^2) :
    x ≤ 2779447296000000 := by
  by_contra hn
  have hx : 2779447296000000 + 1 ≤ x := by omega
  nlinarith only [Nat.mul_le_mul hx hx, h]

-- The largest scalar template in the numerical sweep is not the Gram matrix
-- of an integer matrix: its exact determinant is 7 modulo 11, a nonsquare.
theorem block23_balanced_not_square :
    ¬ ∃ d : ℤ, (d : ℚ)^2 = blockModel 23 [4,4,4,4,4,3] := by
  rintro ⟨d, hd⟩
  rw [block23_value] at hd
  have hi : d*d = 8894085385420800000000000000000 := by
    have hq : (d : ℚ)^2 = 8894085385420800000000000000000 := by
      calc
        (d : ℚ)^2 = 2^44 * 3^2 * 5^12 * 675^2 * 505 := hd
        _ = _ := by norm_num
    have he : d^2 = (8894085385420800000000000000000 : ℤ) := by exact_mod_cast hq
    simpa only [pow_two] using he
  have hm : d*d % 11 = 7 := by rw [hi]; norm_num
  rw [Int.mul_emod] at hm
  have hr : d % 11 = 0 ∨ d % 11 = 1 ∨ d % 11 = 2 ∨ d % 11 = 3 ∨
      d % 11 = 4 ∨ d % 11 = 5 ∨ d % 11 = 6 ∨ d % 11 = 7 ∨
      d % 11 = 8 ∨ d % 11 = 9 ∨ d % 11 = 10 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> norm_num [h] at hm

-- Applies to a Gram matrix even if no sign hypothesis is available.
theorem block23_balanced_not_gram_det (A : ZMatrix 23) :
    ((gram A).det : ℚ) ≠ blockModel 23 [4,4,4,4,4,3] := by
  intro h
  apply block23_balanced_not_square
  refine ⟨A.det, ?_⟩
  rw [gram_det] at h
  simpa [pow_two] using h

end Hadamard
