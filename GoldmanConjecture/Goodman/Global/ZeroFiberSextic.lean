module

public import Goodman.Global.PairBlockEnvelope
public import Goodman.Global.QuinticPairs

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- For any bivalent polynomial vanishing at zero, either the quotient by
    X has only exterior roots or a second interior zero saturates the fiber.
    The second zero is allowed to coincide with the origin. -/
theorem bivalent_zero_fiber_split (P : Polynomial ℂ) (h0 : P.coeff 0 = 0)
    (hv : AtMostValent 2 P.eval) :
    (∃ R : Polynomial ℂ, P = X*R ∧ (∀ z ∈ R.roots, 1 ≤ ‖z‖)) ∨
    (∃ u : ℂ, ∃ Q : Polynomial ℂ, ‖u‖ < 1 ∧ P = X*(X-C u)*Q ∧
      (∀ z ∈ Q.roots, 1 ≤ ‖z‖)) := by
  obtain ⟨R,hR⟩ := (Polynomial.X_pow_dvd_iff).2 (show ∀ j < 1, P.coeff j = 0 by
    intro j hj
    have he : j = 0 := by omega
    rw [he,h0])
  rw [pow_one] at hR
  by_cases hE : ∀ z ∈ R.roots, 1 ≤ ‖z‖
  · exact Or.inl ⟨R,hR,hE⟩
  · have hex : ∃ u ∈ R.roots, ‖u‖ < 1 := by
      push Not at hE
      exact hE
    obtain ⟨u,hu,hu1⟩ := hex
    obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots hu)
    have hf : P = X*(X-C u)*Q := by rw [hR,hQ]; ring
    have hfac : P-C 0 = (X-C 0)*(X-C u)*Q := by simpa using hf
    exact Or.inr ⟨u,Q,hu1,hf,bivalent_pair_quotient_exterior P Q hv 0 0 u (by simp [disk]) hu1 hfac⟩

/-- An explicit zero-fiber pair gives all the shifted coefficient identities. -/
theorem zero_pair_coefficients (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) :
    P.coeff 1 = -(u*Q.coeff 0) ∧
    ∀ j : ℕ, P.coeff (j+2) = Q.coeff j-u*Q.coeff (j+1) := by
  have he : P = X*((X-C u)*Q) := by rw [hf,mul_assoc]
  constructor
  · rw [he,coeff_X_mul,sub_mul,coeff_sub,mul_comm X Q,coeff_mul_X_zero,coeff_C_mul,zero_sub]
  · intro j
    rw [he,show j+2 = (j+1)+1 by omega,coeff_X_mul,sub_mul,coeff_sub,
      mul_comm X Q,coeff_mul_X,coeff_C_mul]

/-- Degree of the exterior quotient after a two-point zero fiber. -/
theorem zero_pair_quotient_degree (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hP : P ≠ 0) : P.natDegree = 2+Q.natDegree := by
  have hQ : Q ≠ 0 := by intro h; apply hP; rw [hf,h,mul_zero]
  have hX : X*(X-C u : Polynomial ℂ) ≠ 0 := by
    apply mul_ne_zero X_ne_zero
    intro h
    have hd := congrArg Polynomial.natDegree h
    rw [natDegree_X_sub_C,natDegree_zero] at hd
    omega
  have hXu : (X-C u : Polynomial ℂ) ≠ 0 := fun h => hX (by rw [h,mul_zero])
  rw [hf,natDegree_mul hX hQ,natDegree_mul X_ne_zero hXu,natDegree_X,natDegree_X_sub_C]

/-- If zero is the only interior zero, and is simple, the whole tail is
    bounded by the exterior binomial row of the quotient by X. -/
theorem simple_zero_exterior_bound (P R : Polynomial ℂ) (hf : P = X*R)
    (hE : ∀ z ∈ R.roots, 1 ≤ ‖z‖) (j : ℕ) :
    ‖P.coeff (j+1)‖ ≤ (R.natDegree.choose j : ℝ)*‖P.coeff 1‖ := by
  have h1 : P.coeff 1 = R.coeff 0 := by rw [hf,coeff_X_mul]
  have hj : P.coeff (j+1) = R.coeff j := by rw [hf,coeff_X_mul]
  rw [hj,h1]
  exact exterior_polynomial_coeff R hE j

/-- For degree six, the fourth coefficient meets Goodman's inequality
    if every nonzero interior zero is at distance at least 1/2 from zero,
    assuming the linear coefficient does not vanish. -/
theorem bivalent_sextic_fourth_annular_zeros (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (ha : ∀ u : ℂ, u ≠ 0 → P.eval u = 0 → ‖u‖ < 1 → (1/2 : ℝ) ≤ ‖u‖) :
    ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hb : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  by_cases h1 : P.coeff 1 = 0
  · exact bivalent_sextic_goodman_critical_origin P hd h0 h1 hv 4 (by decide)
  · rcases bivalent_zero_fiber_split P h0 hv with ⟨R,hR,hE⟩ | ⟨u,Q,hu,hf,hE⟩
    · have hRn : R ≠ 0 := by intro h; apply hP; rw [hR,h,mul_zero]
      have hdeg : R.natDegree = 5 := by
        have h := congrArg Polynomial.natDegree hR
        rw [hd,natDegree_mul X_ne_zero hRn,natDegree_X] at h
        omega
      have hh := simple_zero_exterior_bound P R hR hE 3
      rw [hdeg] at hh
      norm_num [Nat.choose] at hh
      rw [hb]
      linarith only [hh,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
    · have hdeg : Q.natDegree = 4 := by have h := zero_pair_quotient_degree P Q u hf hP; omega
      have hc := zero_pair_coefficients P Q u hf
      have hU : u ≠ 0 := by intro h; apply h1; rw [hc.1,h,zero_mul,neg_zero]
      have he : P.eval u = 0 := by simp [hf]
      have hr := ha u hU he hu
      have hA := congrArg norm hc.1
      rw [norm_neg,norm_mul] at hA
      have hQ2 := exterior_polynomial_coeff Q hE 2
      have hQ3 := exterior_polynomial_coeff Q hE 3
      rw [hdeg] at hQ2 hQ3
      norm_num [Nat.choose] at hQ2 hQ3
      have ht := norm_sub_le (Q.coeff 2) (u*Q.coeff 3)
      rw [norm_mul,← hc.2 2] at ht
      have hs := mul_le_mul_of_nonneg_left hQ3 (norm_nonneg u)
      have hq := mul_le_mul_of_nonneg_right hr (norm_nonneg (Q.coeff 0))
      rw [hb]
      linarith only [ht,hs,hq,hQ2,hA,norm_nonneg (P.coeff 2)]

/-- The two missing odd tail terms give a full fourth-coefficient estimate
    for sextics, with no restriction on the zero-fiber geometry. -/
theorem bivalent_sextic_missing_third_fifth_fourth (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (h3 : P.coeff 3 = 0) (h5 : P.coeff 5 = 0)
    (hv : AtMostValent 2 P.eval) : ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hb : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rcases bivalent_zero_fiber_split P h0 hv with ⟨R,hR,hE⟩ | ⟨u,Q,hu,hf,hE⟩
  · have hRn : R ≠ 0 := by intro h; apply hP; rw [hR,h,mul_zero]
    have hdeg : R.natDegree = 5 := by
      have h := congrArg Polynomial.natDegree hR
      rw [hd,natDegree_mul X_ne_zero hRn,natDegree_X] at h
      omega
    have hh := simple_zero_exterior_bound P R hR hE 3
    rw [hdeg] at hh
    norm_num [Nat.choose] at hh
    rw [hb]
    linarith only [hh,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  · have hdeg : Q.natDegree = 4 := by have h := zero_pair_quotient_degree P Q u hf hP; omega
    have hc := zero_pair_coefficients P Q u hf
    have hA := congrArg norm hc.1
    rw [norm_neg,norm_mul] at hA
    have hq1 : Q.coeff 1 = u*Q.coeff 2 := by
      have h := hc.2 1
      rw [h3] at h
      exact sub_eq_zero.mp h.symm
    have hq3 : Q.coeff 3 = u*Q.coeff 4 := by
      have h := hc.2 3
      rw [h5] at h
      exact sub_eq_zero.mp h.symm
    have hQ2 := exterior_polynomial_coeff Q hE 2
    have hQ4 := exterior_polynomial_coeff Q hE 4
    rw [hdeg] at hQ2 hQ4
    norm_num [Nat.choose] at hQ2 hQ4
    have he0 : Q.coeff 0 = P.coeff 2+u*(u*Q.coeff 2) := by
      have h := hc.2 0
      rw [hq1] at h
      linear_combination -h
    have hbase := norm_add_le (P.coeff 2) (u*(u*Q.coeff 2))
    rw [← he0,norm_mul,norm_mul] at hbase
    have htail := norm_sub_le (Q.coeff 2) (u*(u*Q.coeff 4))
    have he4 : P.coeff 4 = Q.coeff 2-u*(u*Q.coeff 4) := by rw [hc.2 2,hq3]
    rw [← he4,norm_mul,norm_mul] at htail
    have hs2 := mul_le_mul_of_nonneg_left hQ2 (mul_nonneg (norm_nonneg u) (norm_nonneg u))
    have hs4 := mul_le_mul_of_nonneg_left hQ4 (mul_nonneg (norm_nonneg u) (norm_nonneg u))
    have hQ0 := norm_nonneg (Q.coeff 0)
    rw [hb]
    by_cases hr : ‖u‖ ≤ 5/12
    · have hmul := mul_le_mul_of_nonneg_right hr (norm_nonneg (P.coeff 1))
      have hbase' : ‖Q.coeff 0‖ ≤ ‖P.coeff 2‖+6*‖u‖*‖P.coeff 1‖ := by
        nlinarith only [hbase,hs2,congrArg (fun x : ℝ => ‖u‖*x) hA]
      have htail' : ‖P.coeff 4‖ ≤ 6*‖Q.coeff 0‖+‖u‖*‖P.coeff 1‖ := by
        nlinarith only [htail,hs4,hQ2,congrArg (fun x : ℝ => ‖u‖*x) hA]
      nlinarith only [hbase',htail',hmul,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
    · have hr' : (5/12 : ℝ) ≤ ‖u‖ := by linarith
      have hmul := mul_le_mul_of_nonneg_right hr' hQ0
      have hmul' := mul_le_mul_of_nonneg_right hu.le (norm_nonneg (P.coeff 1))
      have htail' : ‖P.coeff 4‖ ≤ 6*‖Q.coeff 0‖+‖u‖*‖P.coeff 1‖ := by
        nlinarith only [htail,hs4,hQ2,congrArg (fun x : ℝ => ‖u‖*x) hA]
      nlinarith only [htail',hmul,hmul',hA,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

/-- Complete Goodman inequalities for degree six when a₃=a₅=0. -/
theorem bivalent_sextic_missing_third_fifth_goodman (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (h3 : P.coeff 3 = 0) (h5 : P.coeff 5 = 0)
    (hv : AtMostValent 2 P.eval) (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases h : n = 3
  · subst n
    rw [h3,norm_zero]
    unfold bound
    exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 2 (j+1) 3 (by have := Finset.mem_range.mp hj; omega) (by decide)) (norm_nonneg _))
  · by_cases h' : n = 4
    · subst n
      exact bivalent_sextic_missing_third_fifth_fourth P hd h0 h3 h5 hv
    · exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
