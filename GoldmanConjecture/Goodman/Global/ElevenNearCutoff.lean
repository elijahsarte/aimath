module

public import Goodman.Global.ElevenNearUniform

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Largest exceptional input index for the exact eleven-factor envelope. -/
def elevenBadInput (p i : ℕ) : ℕ :=
  match p, i with
  | 8, 1 => 7
  | 8, 2 => 4
  | 8, 3 => 2
  | 8, 4 => 1
  | 9, 1 => 7
  | 9, 2 => 3
  | 9, 3 => 1
  | 10, 1 => 6
  | 10, 2 => 2
  | 10, 3 => 1
  | 11, 1 => 5
  | 11, 2 => 1
  | 12, 1 => 3
  | 12, 2 => 1
  | 13, 1 => 2
  | 14, 1 => 1
  | 15, 1 => 1
  | _, _ => 0

set_option maxHeartbeats 12000000 in
theorem eleven_weight_above_cutoff_8 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 8)
    (hi : 0 < i) (hi' : i ≤ 11) (hgood : elevenBadInput 8 i < k) :
    elevenPairWeight ((8 : ℝ)+1-k) i ≤ D 8 k (8+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenBadInput] at hgood <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 12000000 in
theorem eleven_weight_above_cutoff_9 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 9)
    (hi : 0 < i) (hi' : i ≤ 11) (hgood : elevenBadInput 9 i < k) :
    elevenPairWeight ((9 : ℝ)+1-k) i ≤ D 9 k (9+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenBadInput] at hgood <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 12000000 in
theorem eleven_weight_above_cutoff_10 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 10)
    (hi : 0 < i) (hi' : i ≤ 11) (hgood : elevenBadInput 10 i < k) :
    elevenPairWeight ((10 : ℝ)+1-k) i ≤ D 10 k (10+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenBadInput] at hgood <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 12000000 in
theorem eleven_weight_above_cutoff_11 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 11)
    (hi : 0 < i) (hi' : i ≤ 11) (hgood : elevenBadInput 11 i < k) :
    elevenPairWeight ((11 : ℝ)+1-k) i ≤ D 11 k (11+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenBadInput] at hgood <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 12000000 in
theorem eleven_weight_above_cutoff_12 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 12)
    (hi : 0 < i) (hi' : i ≤ 11) (hgood : elevenBadInput 12 i < k) :
    elevenPairWeight ((12 : ℝ)+1-k) i ≤ D 12 k (12+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenBadInput] at hgood <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 12000000 in
theorem eleven_weight_above_cutoff_13 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 13)
    (hi : 0 < i) (hi' : i ≤ 11) (hgood : elevenBadInput 13 i < k) :
    elevenPairWeight ((13 : ℝ)+1-k) i ≤ D 13 k (13+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenBadInput] at hgood <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 12000000 in
theorem eleven_weight_above_cutoff_14 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 14)
    (hi : 0 < i) (hi' : i ≤ 11) (hgood : elevenBadInput 14 i < k) :
    elevenPairWeight ((14 : ℝ)+1-k) i ≤ D 14 k (14+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenBadInput] at hgood <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 12000000 in
theorem eleven_weight_above_cutoff_15 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 15)
    (hi : 0 < i) (hi' : i ≤ 11) (hgood : elevenBadInput 15 i < k) :
    elevenPairWeight ((15 : ℝ)+1-k) i ≤ D 15 k (15+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenBadInput] at hgood <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

theorem eleven_weight_above_cutoff (p k i : ℕ) (hp : 8 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 11) (hgood : elevenBadInput p i < k) :
    elevenPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases hlarge : 16 ≤ p
  · exact eleven_pair_weight_rows_uniform p k i hlarge hk hkp hi hi'
  have hp' : p ≤ 15 := by omega
  interval_cases p
  · exact eleven_weight_above_cutoff_8 k i hk hkp hi hi' hgood
  · exact eleven_weight_above_cutoff_9 k i hk hkp hi hi' hgood
  · exact eleven_weight_above_cutoff_10 k i hk hkp hi hi' hgood
  · exact eleven_weight_above_cutoff_11 k i hk hkp hi hi' hgood
  · exact eleven_weight_above_cutoff_12 k i hk hkp hi hi' hgood
  · exact eleven_weight_above_cutoff_13 k i hk hkp hi hi' hgood
  · exact eleven_weight_above_cutoff_14 k i hk hkp hi hi' hgood
  · exact eleven_weight_above_cutoff_15 k i hk hkp hi hi' hgood

/-- A single exact-degree theorem covering all eleven-factor tail and initial-zero regions. -/
theorem polynomial_degree_eq_p_add_eleven_goodman_cutoff (P : Polynomial ℂ) (p : ℕ)
    (hp : 8 ≤ p) (hd : P.natDegree = p+11) (h0 : P.coeff 0 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n)
    (hlow : ∀ k : ℕ, 0 < k → k ≤ elevenBadInput p (n-p) → P.coeff k = 0) :
    ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hnd : n ≤ p+11
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 9 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 9 b n at h
    have he : p+(n-p) = n := by omega
    have hs := eleven_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    by_cases hjlow : j+1 ≤ elevenBadInput p (n-p)
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := eleven_weight_above_cutoff p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

/-- A strict violation requires a nonzero coefficient in the exceptional input block. -/
theorem polynomial_degree_eq_p_add_eleven_counterexample_cutoff (P : Polynomial ℂ) (p : ℕ)
    (hp : 8 ≤ p) (hd : P.natDegree = p+11) (h0 : P.coeff 0 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) :
    ∃ k : ℕ, 0 < k ∧ k ≤ elevenBadInput p (n-p) ∧ P.coeff k ≠ 0 := by
  by_contra h
  have hz : ∀ k : ℕ, 0 < k → k ≤ elevenBadInput p (n-p) → P.coeff k = 0 := by
    intro k hk hkp
    by_contra hne
    exact h ⟨k,hk,hkp,hne⟩
  exact (not_lt_of_ge (polynomial_degree_eq_p_add_eleven_goodman_cutoff P p hp hd h0 hv n hn hz)) hbad

end Goodman
end
end
