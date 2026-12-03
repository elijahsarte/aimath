module

public import Goodman.Global.ReciprocalDerivative

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The coefficient of a reflected polynomial at an in-range index. -/
theorem reflect_coeff_in_range (P : Polynomial ℂ) (d j : ℕ) (hj : j ≤ d) :
    (Polynomial.reflect d P).coeff j = P.coeff (d-j) := by
  rw [Polynomial.coeff_reflect]
  change P.coeff (if j ≤ d then d-j else j) = P.coeff (d-j)
  simp [hj]

/-- Evaluation of the reflection at a nonzero reciprocal. -/
theorem reflect_eval_reciprocal (P : Polynomial ℂ) (d : ℕ) (hd : P.natDegree ≤ d)
    (z : ℂ) (hz : z ≠ 0) : (Polynomial.reflect d P).eval z⁻¹ * z^d = P.eval z := by
  let _ : Invertible z := invertibleOfNonzero hz
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z d P hd
  rw [invOf_eq_inv] at h
  exact h

/-- Reversing a nonzero exterior polynomial places all roots in the closed
    disk, and preserves its degree because its constant term is nonzero. -/
theorem exterior_reflect_closed (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) :
    (Polynomial.reflect Q.natDegree Q).natDegree = Q.natDegree ∧
    (∀ z ∈ (Polynomial.reflect Q.natDegree Q).rootSet ℂ, ‖z‖ ≤ 1) := by
  have h0 : Q.coeff 0 ≠ 0 := by
    intro h
    have he : Q.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero,h]
    have hh := hE 0 ((mem_roots hQ).2 he)
    rw [norm_zero] at hh
    norm_num at hh
  constructor
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_reflect_le.trans (max_self _).le
    · rw [reflect_coeff_in_range Q Q.natDegree Q.natDegree le_rfl,Nat.sub_self]
      exact h0
  · intro z hz
    by_contra hn
    have hzn : 1 < ‖z‖ := lt_of_not_ge hn
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hzn)
    have he : (Polynomial.reflect Q.natDegree Q).eval z = 0 := by
      simpa using (Polynomial.mem_rootSet.mp hz).2
    have h := reflect_eval_reciprocal Q Q.natDegree le_rfl z⁻¹ (inv_ne_zero hz0)
    rw [inv_inv,he,zero_mul] at h
    have hh := hE z⁻¹ ((mem_roots hQ).2 h.symm)
    rw [norm_inv,inv_eq_one_div] at hh
    have hle := (le_div_iff₀ (norm_pos_iff.mpr hz0)).mp hh
    linarith only [hle,hzn]

/-- The reciprocal derivative, or polar derivative at zero in the original
    coordinate. It has coefficient (d-j) q_j and stays exterior. -/
def exteriorPolar (Q : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.reflect (Q.natDegree-1) (Polynomial.reflect Q.natDegree Q).derivative

theorem exterior_polar_coeff (Q : Polynomial ℂ) (j : ℕ) (hj : j < Q.natDegree) :
    (exteriorPolar Q).coeff j = ((Q.natDegree-j : ℕ) : ℂ)*Q.coeff j := by
  unfold exteriorPolar
  rw [reflect_coeff_in_range (Polynomial.reflect Q.natDegree Q).derivative (Q.natDegree-1) j (by omega),coeff_derivative]
  have he : Q.natDegree-1-j+1 = Q.natDegree-j := by omega
  have hc : ((Q.natDegree-1-j : ℕ) : ℂ)+1 = ((Q.natDegree-j : ℕ) : ℂ) := by exact_mod_cast he
  rw [he,hc,reflect_coeff_in_range Q Q.natDegree (Q.natDegree-j) (Nat.sub_le _ _),show Q.natDegree-(Q.natDegree-j) = j by omega]
  ring

/-- The reflected derivative of every positive-degree exterior polynomial
    remains exterior by Gauss–Lucas. No missing-term assumption is needed. -/
theorem exterior_polar_roots (Q : Polynomial ℂ) (hd : 0 < Q.natDegree)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) : ∀ z ∈ (exteriorPolar Q).roots, 1 ≤ ‖z‖ := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨hdR,hR⟩ := exterior_reflect_closed Q hQ hE
  let R := Polynomial.reflect Q.natDegree Q
  have hdR' : R.natDegree = Q.natDegree := hdR
  have hRne : R ≠ 0 := by intro h; rw [h,natDegree_zero] at hdR'; omega
  have hRpos : 0 < R.degree := by
    rw [degree_eq_natDegree hRne,hdR']; exact_mod_cast hd
  have hDne : R.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hDdeg : R.derivative.natDegree ≤ Q.natDegree-1 := by
    exact (Polynomial.natDegree_derivative_le R).trans (by rw [hdR'])
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h
    have he : Q.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero,h]
    have hh := hE 0 ((mem_roots hQ).2 he)
    rw [norm_zero] at hh
    norm_num at hh
  have hS0 : (exteriorPolar Q).coeff 0 ≠ 0 := by
    rw [exterior_polar_coeff Q 0 hd,Nat.sub_zero]
    exact mul_ne_zero (by exact_mod_cast hd.ne') hQ0
  intro z hz
  have he : (exteriorPolar Q).eval z = 0 := isRoot_of_mem_roots hz
  have hz0 : z ≠ 0 := by
    intro h
    apply hS0
    rw [h,← coeff_zero_eq_eval_zero] at he
    exact he
  have hh := reflect_eval_reciprocal R.derivative (Q.natDegree-1) hDdeg z⁻¹ (inv_ne_zero hz0)
  rw [inv_inv] at hh
  have hh' : (exteriorPolar Q).eval z * (z⁻¹)^(Q.natDegree-1) = R.derivative.eval z⁻¹ := hh
  rw [he,zero_mul] at hh'
  have hm : z⁻¹ ∈ R.derivative.rootSet ℂ := Polynomial.mem_rootSet.mpr ⟨hDne,by simpa using hh'.symm⟩
  have hle := derivative_roots_closed_disk R hRpos hR hm
  rw [norm_inv,inv_eq_one_div] at hle
  have hbound := (div_le_iff₀ (norm_pos_iff.mpr hz0)).mp hle
  linarith only [hbound]

/-- The exact degree of the polar derivative, rather than the original
    degree minus one, determines the weighted exterior envelope. -/
theorem exterior_polar_weighted_bound (Q : Polynomial ℂ)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (j : ℕ) (hj : j < Q.natDegree) :
    ((Q.natDegree-j : ℕ) : ℝ) * ‖Q.coeff j‖ ≤
      ((exteriorPolar Q).natDegree.choose j : ℝ) * Q.natDegree * ‖Q.coeff 0‖ := by
  have hd : 0 < Q.natDegree := by omega
  have h := exterior_polynomial_coeff (exteriorPolar Q) (exterior_polar_roots Q hd hE) j
  rw [exterior_polar_coeff Q j hj,exterior_polar_coeff Q 0 hd,Nat.sub_zero,norm_mul,norm_mul] at h
  simp only [Complex.norm_natCast] at h
  nlinarith only [h]

end Goodman
end
end
