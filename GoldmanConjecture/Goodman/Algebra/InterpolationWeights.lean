module

public import Goodman.Algebra.Interpolation

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

private def gap (x j : ℕ) : ℝ := (x : ℝ)^2 - ((j+1 : ℕ) : ℝ)^2

/-- Multiplying consecutive quadratic factors supplies both sides of the factorial. -/
private theorem gap_product (p n : ℕ) (hn : p < n) :
    (∏ j ∈ Finset.range p, gap n j) * n * (n-p-1).factorial = (n+p).factorial := by
  induction p with
  | zero =>
    have e : n - 1 + 1 = n := by omega
    have h := Nat.factorial_succ (n-1)
    rw [e] at h
    simpa using (congrArg (Nat.cast : ℕ → ℝ) h.symm)
  | succ p ih =>
    let t := n - (p+1) - 1
    have ht : t + 1 = n-p-1 := by dsimp [t]; omega
    have hr : (↑(t+1) : ℝ) = n - (p+1 : ℝ) := by
      have e : t+1 + (p+1) = n := by dsimp [t]; omega
      exact eq_sub_of_add_eq (by exact_mod_cast e)
    have hf : ((n-p-1).factorial : ℝ) = (n-(p+1 : ℝ)) * t.factorial := by
      rw [← ht, Nat.factorial_succ, Nat.cast_mul, hr]
    have hi := ih (by omega)
    rw [Finset.prod_range_succ, show n+(p+1) = (n+p)+1 by omega,
      Nat.factorial_succ (n+p), Nat.cast_mul]
    change _ * n * (t.factorial : ℝ) = _
    rw [← hi, hf]
    unfold gap
    push_cast
    ring

/-- The denominator has one sign change for each interpolation node above k. -/
private theorem denominator_product (k p : ℕ) (hk : 0 < k) (hp : k ≤ p) :
    (∏ j ∈ (Finset.range p).erase (k-1), gap k j) * (2 * (k : ℝ)^2) =
      (-1 : ℝ)^(p-k) * (p+k).factorial * (p-k).factorial := by
  induction p, hp using Nat.le_induction with
  | base =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    have he : (Finset.range l.succ).erase (l.succ-1) = Finset.range l := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    rw [he]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
    have h := gap_product l (l+1) (by omega)
    have e : l+1-l-1 = 0 := by omega
    simp only [e, Nat.factorial_zero, Nat.cast_one, mul_one] at h
    rw [show l+1+(l+1) = (l+1+l)+1 by omega, Nat.factorial_succ, Nat.cast_mul, ← h]
    push_cast
    ring
  | succ p hp ih =>
    have ne : k-1 ≠ p := by omega
    have nh : p ∉ (Finset.range p).erase (k-1) :=
      fun h => Finset.notMem_range_self (Finset.mem_of_mem_erase h)
    rw [Finset.range_add_one, Finset.erase_insert_of_ne ne.symm, Finset.prod_insert nh,
      show p+1-k = (p-k)+1 by omega, pow_succ (-1 : ℝ), Nat.factorial_succ (p-k),
      show p+1+k = (p+k)+1 by omega, Nat.factorial_succ (p+k),
      mul_assoc, ih]
    unfold gap
    push_cast [Nat.cast_sub hp]
    ring

/-- Every exterior node evaluates to the signed factorial weight in Goodman's bound. -/
theorem oddBasis_eq_signed_D (p k n : ℕ) (hk : 0 < k) (hp : k ≤ p) (hn : p < n) :
    oddBasis p k n = (-1 : ℝ)^(p-k) * D p k n := by
  let nodes := (Finset.range p).erase (k-1)
  let numerator := ∏ j ∈ nodes, gap n j
  let denominator := ∏ j ∈ nodes, gap k j
  let sign := (-1 : ℝ)^(p-k)
  have mem : k-1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hnumer : numerator * ((n : ℝ)^2 - (k : ℝ)^2) * n * (n-p-1).factorial =
      (n+p).factorial := by
    have he := Finset.prod_erase_mul (Finset.range p) (gap n) mem
    have e : gap n (k-1) = (n : ℝ)^2 - (k : ℝ)^2 := by
      unfold gap
      rw [show k-1+1 = k by omega]
    rw [e] at he
    change numerator * _ = _ at he
    rw [he]
    exact gap_product p n hn
  have hden : denominator * (2 * (k : ℝ)^2) = sign * (p+k).factorial * (p-k).factorial :=
    denominator_product k p hk hp
  have hs : sign * sign = 1 := by simp [sign, ← mul_pow]
  have hfac : ((p+k).factorial : ℝ) * (p-k).factorial =
      sign * (denominator * (2 * (k : ℝ)^2)) := by
    rw [hden]
    linear_combination - ((p+k).factorial : ℝ) * (p-k).factorial * hs
  have hd : denominator ≠ 0 := by
    intro h
    rw [h, zero_mul, mul_zero] at hfac
    exact (ne_of_gt (by positivity : 0 < ((p+k).factorial : ℝ) * (p-k).factorial)) hfac
  have hgap : (n : ℝ)^2 - (k : ℝ)^2 ≠ 0 := by
    have h : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    nlinarith [sq_nonneg ((n : ℝ) - k), mul_pos (sub_pos.mpr h) hk']
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have htail : ((n-p-1).factorial : ℝ) ≠ 0 := by positivity
  have hsign : sign ≠ 0 := by simp [sign]
  unfold oddBasis
  rw [Finset.prod_div_distrib]
  change (n : ℝ) / k * (numerator / denominator) = sign * D p k n
  unfold D
  rw [← hnumer, hfac]
  field_simp

/-- The absolute interpolation weights are precisely the positive Goodman weights. -/
theorem abs_oddBasis_eq_D (p k n : ℕ) (hk : 0 < k) (hp : k ≤ p) (hn : p < n) :
    |oddBasis p k n| = D p k n := by
  rw [oddBasis_eq_signed_D p k n hk hp hn, abs_mul, abs_pow]
  simp [abs_of_nonneg (d_nonneg p k n hp hn)]

/-- Multiplication by the quadratic factor raises the Koebe-power coefficient row. -/
theorem koebe_choose_quadratic_step {R : Type*} [CommRing R] (m n : ℕ) (hm : 0 < m) :
    ((n : R)^2 - (m : R)^2) * ((n+m-1).choose (2*m-1) : R) =
      (2 * (m : R)) * (2 * m + 1) * ((n+(m+1)-1).choose (2*(m+1)-1) : R) := by
  rw [show n+(m+1)-1 = n+m by omega, show 2*(m+1)-1 = 2*m+1 by omega]
  by_cases h : m ≤ n
  · have h₁ := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq (n+m-1) (2*m-1))
    rw [show n+m-1+1 = n+m by omega, show 2*m-1+1 = 2*m by omega] at h₁
    have h₂ := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq (n+m) (2*m))
    rw [show n+m-2*m = n-m by omega] at h₂
    push_cast [Nat.cast_sub h] at h₁ h₂
    linear_combination ((n : R) - m) * h₁ - (2 * (m : R)) * h₂
  · rw [Nat.choose_eq_zero_of_lt (show n+m-1 < 2*m-1 by omega),
      Nat.choose_eq_zero_of_lt (show n+m < 2*m+1 by omega)]
    simp

end Goodman

end
end
