module

public import Goodman.Global.PowerCoefficientTransfer
public import Mathlib.Data.Nat.Choose.Vandermonde

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- Vandermonde's identity contains the original binomial row as a
    summand, so multiplying both indices by a positive integer cannot
    decrease the binomial coefficient. -/
theorem choose_positive_scale (m n k : ℕ) (hm : 0 < m) (hk : k ≤ n) :
    n.choose k ≤ (m*n).choose (m*k) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_mul,Nat.succ_mul,Nat.add_choose_eq]
  have hpos : 1 ≤ (t*n).choose (t*k) := Nat.choose_pos (Nat.mul_le_mul_left t hk)
  calc
    n.choose k = 1*n.choose k := by simp
    _ ≤ (t*n).choose (t*k) * n.choose k := Nat.mul_le_mul_right _ hpos
    _ ≤ _ := by
      apply Finset.single_le_sum (a := (t*k,k)) (fun ij _ => Nat.zero_le ((t*n).choose ij.1 * n.choose ij.2))
      simp

/-- Separate the scale-invariant rational factor from two integer
    binomial factors in the Goodman weight. -/
theorem d_eq_binomial_product (p k n : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hpn : p < n) :
    D p k n = (2*(k : ℝ)*((n : ℝ)-p)/((n : ℝ)^2-(k : ℝ)^2)) *
      ((n+p).choose (p+k) : ℝ) * ((n-k).choose (p-k) : ℝ) := by
  have ha := Nat.choose_mul_factorial_mul_factorial (by omega : p+k ≤ n+p)
  rw [show n+p-(p+k) = n-k by omega] at ha
  have hb := Nat.choose_mul_factorial_mul_factorial (by omega : p-k ≤ n-k)
  rw [show n-k-(p-k) = n-p by omega] at hb
  have ha' : ((n+p).choose (p+k) : ℝ)*((p+k).factorial : ℝ)*((n-k).factorial : ℝ) =
      ((n+p).factorial : ℝ) := by exact_mod_cast ha
  have hb' : ((n-k).choose (p-k) : ℝ)*((p-k).factorial : ℝ)*((n-p).factorial : ℝ) =
      ((n-k).factorial : ℝ) := by exact_mod_cast hb
  have hstep : ((n-p).factorial : ℝ) = ((n : ℝ)-p)*((n-p-1).factorial : ℝ) := by
    have h : 0 < n-p := by omega
    have hcast : ((n-p : ℕ) : ℝ) = (n : ℝ)-p := Nat.cast_sub hpn.le
    rw [← hcast]
    generalize n-p = a at h ⊢
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    simp [Nat.factorial_succ]
  have hprod : ((n+p).choose (p+k) : ℝ)*((n-k).choose (p-k) : ℝ)*
      ((p+k).factorial : ℝ)*((p-k).factorial : ℝ)*((n-p-1).factorial : ℝ)*((n : ℝ)-p) =
      ((n+p).factorial : ℝ) := by
    calc
      _ = ((n+p).choose (p+k) : ℝ)*((p+k).factorial : ℝ)*
          (((n-k).choose (p-k) : ℝ)*((p-k).factorial : ℝ)*((n-p).factorial : ℝ)) := by
            rw [hstep]; ring
      _ = _ := by rw [hb',ha']
  have hkn : (k : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt hkp hpn)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < (n : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hkn) (add_pos (lt_trans hk' hkn) hk')]
  unfold D
  rw [← hprod]
  have hfa : ((p+k).factorial : ℝ) ≠ 0 := by positivity
  have hfb : ((p-k).factorial : ℝ) ≠ 0 := by positivity
  have hfc : ((n-p-1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfa,hfb,hfc,hs.ne']

/-- Every Goodman weight is nondecreasing under simultaneous integer
    scaling of valence, source index and target index. -/
theorem d_positive_scale (m p k n : ℕ) (hm : 0 < m) (hk : 0 < k) (hkp : k ≤ p) (hpn : p < n) :
    D p k n ≤ D (m*p) (m*k) (m*n) := by
  have hmk : 0 < m*k := Nat.mul_pos hm hk
  have hmp : m*k ≤ m*p := Nat.mul_le_mul_left m hkp
  have hmn : m*p < m*n := Nat.mul_lt_mul_of_pos_left hpn hm
  rw [d_eq_binomial_product p k n hk hkp hpn,d_eq_binomial_product (m*p) (m*k) (m*n) hmk hmp hmn]
  rw [← Nat.mul_add,← Nat.mul_add,← Nat.mul_sub,← Nat.mul_sub]
  have hA : ((n+p).choose (p+k) : ℝ) ≤ ((m*(n+p)).choose (m*(p+k)) : ℝ) := by
    exact_mod_cast choose_positive_scale m (n+p) (p+k) hm (by omega)
  have hB : ((n-k).choose (p-k) : ℝ) ≤ ((m*(n-k)).choose (m*(p-k)) : ℝ) := by
    exact_mod_cast choose_positive_scale m (n-k) (p-k) hm (by omega)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hkn : (k : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt hkp hpn)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpn' : (p : ℝ) < n := by exact_mod_cast hpn
  have hs : 0 < (n : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hkn) (add_pos (lt_trans hk' hkn) hk')]
  have he : 2*((m*k : ℕ) : ℝ)*(((m*n : ℕ) : ℝ)-((m*p : ℕ) : ℝ))/
      (((m*n : ℕ) : ℝ)^2-((m*k : ℕ) : ℝ)^2) =
      2*(k : ℝ)*((n : ℝ)-p)/((n : ℝ)^2-(k : ℝ)^2) := by
    push_cast
    rw [show (m : ℝ)*(n : ℝ)-(m : ℝ)*(p : ℝ) = (m : ℝ)*((n : ℝ)-p) by ring,
      show ((m : ℝ)*(n : ℝ))^2-((m : ℝ)*(k : ℝ))^2 = (m : ℝ)^2*((n : ℝ)^2-(k : ℝ)^2) by ring]
    field_simp [hm',hs.ne']
  rw [he]
  have hpos : 0 ≤ 2*(k : ℝ)*((n : ℝ)-p)/((n : ℝ)^2-(k : ℝ)^2) := by
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hpn'.le)) hs.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA hpos) hB (by positivity) (by positivity)

/-- A reduced Goodman row transfers to any lifted coefficient sequence
    at a multiple index. Other initial coefficients can only increase the
    upper bound. This result uses no polynomial degree restriction. -/
theorem scaled_goodman_row_transfer (m p n : ℕ) (hm : 0 < m) (hpn : p < n)
    (b c : ℕ → ℂ) (hc : ∀ j, c (m*j) = b j)
    (hrow : ‖b n‖ ≤ bound p n b) : ‖c (m*n)‖ ≤ bound (m*p) (m*n) c := by
  classical
  let f : ℕ → ℕ := fun j => m*(j+1)-1
  have hf (j : ℕ) : f j+1 = m*(j+1) := by
    dsimp only [f]
    have hh : 0 < m*(j+1) := Nat.mul_pos hm (by omega)
    omega
  have hinj : Function.Injective f := by
    intro i j hij
    have he : m*(i+1) = m*(j+1) := by rw [← hf i,← hf j,hij]
    have he' : (m : ℝ)*((i : ℝ)+1) = (m : ℝ)*((j : ℝ)+1) := by exact_mod_cast he
    have hcancel : (i : ℝ)+1 = (j : ℝ)+1 :=
      mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0) he'
    exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith only [hcancel])
  have hsub : (Finset.range p).image f ⊆ Finset.range (m*p) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hj' := Finset.mem_range.mp hj
    have hh := Nat.mul_le_mul_left m (show j+1 ≤ p by omega)
    rw [← hf j] at hh
    exact Finset.mem_range.mpr (by omega)
  rw [hc n]
  apply hrow.trans
  unfold bound
  calc
    _ ≤ ∑ j ∈ Finset.range p, D (m*p) (f j+1) (m*n)*‖c (f j+1)‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [hf j,hc]
      exact mul_le_mul_of_nonneg_right (d_positive_scale m p (j+1) n hm (by omega)
        (by have hh := Finset.mem_range.mp hj; omega) hpn) (norm_nonneg _)
    _ = ∑ j ∈ (Finset.range p).image f, D (m*p) (j+1) (m*n)*‖c (j+1)‖ := by
      rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro j hj _
      exact mul_nonneg (d_nonneg _ _ _ (by have hh := Finset.mem_range.mp hj; omega)
        (Nat.mul_lt_mul_of_pos_left hpn hm)) (norm_nonneg _)

end Goodman
end
end
