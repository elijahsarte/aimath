module

public import Hadamard.Algebra.Parity
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Polynomial determinant for a symmetric three-row Gram matrix.
def tripleModel (n a b c : ℤ) : ℤ := n^3 - n*(a^2+b^2+c^2) + 2*a*b*c

theorem tripleModel_det (n a b c : ℤ) :
    (!![n, a, b; a, n, c; b, c, n] : ZMatrix 3).det = tripleModel n a b c := by
  rw [Matrix.det_fin_three]
  change n*n*n - n*c*c - a*a*n + a*c*b + b*a*c - b*n*b = tripleModel n a b c
  unfold tripleModel
  ring

-- Dropping two correlations cannot increase the determinant past this pair bound.
theorem tripleModel_pair (n a b c : ℤ) (ha : -n ≤ a) (ha' : a ≤ n) :
    tripleModel n a b c ≤ n^3 - n*a^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr ha') (sq_nonneg (b+c))
  have hm := mul_nonneg (show 0 ≤ n+a by omega) (sq_nonneg (b-c))
  unfold tripleModel
  nlinarith only [hp, hm]

theorem tripleModel_exceptional (n a b c : ℤ) (hn : 1 ≤ n)
    (ha : -n ≤ a) (ha' : a ≤ n) (hm : a % 4 = 3) (he : a ≠ -1) :
    tripleModel n a b c ≤ n^3 - 9*n := by
  have hsq : 9 ≤ a^2 := by
    have hd : a ≤ -3 ∨ 3 ≤ a := by omega
    rcases hd with h | h
    · have hp := mul_nonneg (show 0 ≤ -a-3 by omega) (show 0 ≤ -a+3 by omega)
      nlinarith only [hp]
    · have hp := mul_nonneg (show 0 ≤ a-3 by omega) (show 0 ≤ a+3 by omega)
      nlinarith only [hp]
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ n by omega)
  have hpair := tripleModel_pair n a b c ha ha'
  unfold tripleModel at hpair ⊢
  nlinarith only [hpair, hmul]

-- For n = 3 mod 4 after parity normalization, the sharp scalar maximum
-- occurs at the all-minus-one triple, not the all-plus-one triple.
theorem tripleModel_mod_four_bound (n a b c : ℤ) (hn : 1 ≤ n)
    (ha : -n ≤ a) (ha' : a ≤ n) (hb : -n ≤ b) (hb' : b ≤ n)
    (hc : -n ≤ c) (hc' : c ≤ n)
    (hma : a % 4 = 3) (hmb : b % 4 = 3) (hmc : c % 4 = 3) :
    tripleModel n a b c ≤ n^3 - 3*n - 2 := by
  by_cases ea : a = -1
  · by_cases eb : b = -1
    · by_cases ec : c = -1
      · rw [ea, eb, ec]
        apply le_of_eq
        unfold tripleModel
        ring
      · have h := tripleModel_exceptional n c a b hn hc hc' hmc ec
        have he : tripleModel n a b c = tripleModel n c a b := by unfold tripleModel; ring
        rw [he]
        linarith only [h, hn]
    · have h := tripleModel_exceptional n b a c hn hb hb' hmb eb
      have he : tripleModel n a b c = tripleModel n b a c := by unfold tripleModel; ring
      rw [he]
      linarith only [h, hn]
  · have h := tripleModel_exceptional n a b c hn ha ha' hma ea
    linarith only [h, hn]

theorem rowDot_interval {κ : Type*} [Fintype κ] {u v : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1) :
    -(Fintype.card κ : ℤ) ≤ rowDot u v ∧ rowDot u v ≤ (Fintype.card κ : ℤ) := by
  constructor
  · have h : (∑ _k : κ, (-1 : ℤ)) ≤ ∑ k : κ, u k*v k := by
      apply Finset.sum_le_sum
      intro k _
      rcases hu k with a | a <;> rcases hv k with b | b <;> norm_num [a,b]
    simpa [rowDot] using h
  · have h : (∑ k : κ, u k*v k) ≤ ∑ _k : κ, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro k _
      rcases hu k with a | a <;> rcases hv k with b | b <;> norm_num [a,b]
    simpa [rowDot] using h

-- Unconditional for the three normalized rows of every sign matrix of length 3 mod 4.
theorem normalized_triple_bound {κ : Type*} [Fintype κ] {u v w : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hw : ∀ k, w k = 1 ∨ w k = -1) (hn : Fintype.card κ % 4 = 3) :
    tripleModel (Fintype.card κ : ℤ) (rowDot (evenRow u) (evenRow v))
      (rowDot (evenRow u) (evenRow w)) (rowDot (evenRow v) (evenRow w)) ≤
      (Fintype.card κ : ℤ)^3 - 3*(Fintype.card κ : ℤ) - 2 := by
  have ho : Fintype.card κ % 2 = 1 := by omega
  have huv := rowDot_interval (evenRow_sign hu) (evenRow_sign hv)
  have huw := rowDot_interval (evenRow_sign hu) (evenRow_sign hw)
  have hvw := rowDot_interval (evenRow_sign hv) (evenRow_sign hw)
  have h1 := odd_normalized_dot_mod_four hu hv ho
  have h2 := odd_normalized_dot_mod_four hu hw ho
  have h3 := odd_normalized_dot_mod_four hv hw ho
  apply tripleModel_mod_four_bound
  · omega
  · exact huv.1
  · exact huv.2
  · exact huw.1
  · exact huw.2
  · exact hvw.1
  · exact hvw.2
  · omega
  · omega
  · omega

end Hadamard
