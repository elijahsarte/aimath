module

public import Hadamard.Algebra.Parity
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Every realizable Gram triple obeys a cut-polytope inequality, independent of PSD.
theorem triple_cut {κ : Type*} [Fintype κ] {u v w : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hw : ∀ k, w k = 1 ∨ w k = -1) :
    rowDot u v + rowDot u w - rowDot v w ≤ (Fintype.card κ : ℤ) := by
  unfold rowDot
  have h : (∑ k : κ, (u k*v k + u k*w k - v k*w k)) ≤ ∑ _k : κ, (1 : ℤ) := by
    apply Finset.sum_le_sum
    intro k _
    rcases hu k with a | a <;> rcases hv k with b | b <;> rcases hw k with c | c <;>
      norm_num [a,b,c]
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] using h

-- Necessary order restriction, independently of the analytic determinant bound.
theorem orthogonal_order_mod_four {n : ℕ} (hn : 3 ≤ n) {A : ZMatrix n}
    (hA : orthogonalSigns (Fin n) A) : n % 4 = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by
    intro h
    have e := congrArg Fin.val h
    change 0 = 1 at e
    omega
  have hik : i ≠ k := by
    intro h
    have e := congrArg Fin.val h
    change 0 = 2 at e
    omega
  have hjk : j ≠ k := by
    intro h
    have e := congrArg Fin.val h
    change 1 = 2 at e
    omega
  have off (a b : Fin n) (hab : a ≠ b) : rowDot (A a) (A b) = 0 := by
    change gram A a b = 0
    rw [hA.2]
    simp [hab]
  have hh := three_orthogonal_order (hA.1 i) (hA.1 j) (hA.1 k)
    (off i j hij) (off i k hik) (off j k hjk)
  simpa using hh

-- Five sign rows: the squared sum of an odd number of signs is at least one.
-- This is the all-positive pentagonal inequality, independent of PSD.
theorem pentagonal_cut {κ : Type*} [Fintype κ] {u v w x y : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hw : ∀ k, w k = 1 ∨ w k = -1) (hx : ∀ k, x k = 1 ∨ x k = -1)
    (hy : ∀ k, y k = 1 ∨ y k = -1) :
    -2 * (Fintype.card κ : ℤ) ≤
      rowDot u v + rowDot u w + rowDot u x + rowDot u y +
      rowDot v w + rowDot v x + rowDot v y + rowDot w x + rowDot w y + rowDot x y := by
  unfold rowDot
  have h : (∑ _k : κ, (-2 : ℤ)) ≤ ∑ k : κ,
      (u k*v k + u k*w k + u k*x k + u k*y k + v k*w k +
        v k*x k + v k*y k + w k*x k + w k*y k + x k*y k) := by
    apply Finset.sum_le_sum
    intro k _
    rcases hu k with a | a <;> rcases hv k with b | b <;>
      rcases hw k with c | c <;> rcases hx k with d | d <;>
      rcases hy k with e | e <;> norm_num [a,b,c,d,e]
  simpa [Finset.sum_add_distrib, mul_comm] using h

-- Sign-row multiplication preserves squared determinants (hence scores).
theorem row_sign_det_sq {n : ℕ} (A : ZMatrix n) (s : Fin n → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (Matrix.diagonal s * A).det * (Matrix.diagonal s * A).det = A.det * A.det := by
  rw [Matrix.det_mul, Matrix.det_diagonal]
  have hp : (∏ i, s i) * (∏ i, s i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => sign_sq (hs i))
  calc
    ((∏ i, s i) * A.det) * ((∏ i, s i) * A.det) =
        ((∏ i, s i) * (∏ i, s i)) * (A.det * A.det) := by ring
    _ = _ := by rw [hp, one_mul]

-- Convert odd-order parity into a quantitative principal-minor restriction.
theorem odd_pair_minor_bound {κ : Type*} [Fintype κ] {u v : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hn : Fintype.card κ % 2 = 1) :
    (Fintype.card κ : ℤ)^2 - rowDot u v ^ 2 ≤ (Fintype.card κ : ℤ)^2 - 1 := by
  have hz := odd_order_no_orthogonality hu hv hn
  have hs : 1 ≤ rowDot u v ^ 2 := by
    by_cases h : 0 ≤ rowDot u v
    · have h1 : 1 ≤ rowDot u v := by omega
      have hm := mul_le_mul h1 h1 (by norm_num : (0 : ℤ) ≤ 1) (by omega : 0 ≤ rowDot u v)
      simpa [pow_two] using hm
    · have h1 : rowDot u v ≤ -1 := by omega
      have hm := mul_le_mul (show (1 : ℤ) ≤ -rowDot u v by omega)
        (show (1 : ℤ) ≤ -rowDot u v by omega) (by norm_num : (0 : ℤ) ≤ 1)
        (by omega : 0 ≤ -rowDot u v)
      simpa [pow_two] using hm
  linarith

-- For order 2 mod 4, the same parity class has inner product at least 2 in magnitude.
theorem even_pair_minor_bound {κ : Type*} [Fintype κ] {u v : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hn : Fintype.card κ % 4 = 2) (hp : negCount u % 2 = negCount v % 2) :
    (Fintype.card κ : ℤ)^2 - rowDot u v ^ 2 ≤ (Fintype.card κ : ℤ)^2 - 4 := by
  have hc := same_type_mod_four hu hv hp
  have hs : 4 ≤ rowDot u v ^ 2 := by
    by_cases h : 0 ≤ rowDot u v
    · have h2 : 2 ≤ rowDot u v := by omega
      have hm := mul_le_mul h2 h2 (by norm_num : (0 : ℤ) ≤ 2) (by omega : 0 ≤ rowDot u v)
      nlinarith only [hm]
    · have h2 : rowDot u v ≤ -2 := by omega
      have hm := mul_le_mul (show (2 : ℤ) ≤ -rowDot u v by omega)
        (show (2 : ℤ) ≤ -rowDot u v by omega) (by norm_num : (0 : ℤ) ≤ 2)
        (by omega : 0 ≤ -rowDot u v)
      nlinarith only [hm]
  linarith

end Hadamard
