module

public import Goodman.Global.SaturatedFiber
public import Goodman.Global.ThreeExteriorRoots

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Saturation by two interior linear factors, possibly coincident. -/
theorem bivalent_pair_quotient_exterior (P Q : Polynomial ℂ) (hv : AtMostValent 2 P.eval)
    (w s t : ℂ) (hs : s ∈ disk) (ht : t ∈ disk)
    (hf : P-C w = (X-C s)*(X-C t)*Q) : ∀ a ∈ Q.roots, 1 ≤ ‖a‖ := by
  intro a ha
  apply le_of_not_gt
  intro hlt
  obtain ⟨R,hR⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots ha)
  refine polynomial_no_repeated_factor P 2 hv w ![s,t,a] ?_ R ?_
  · intro i
    fin_cases i
    · exact hs
    · exact ht
    · exact hlt
  · rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
    change P-C w = ((X-C s)*((X-C t)*((X-C a)*1)))*R
    rw [hf,hR]
    ring

/-- A sufficiently large middle coefficient forces a small root of a
    quadratic. The proof uses exact reciprocal-root identities. -/
theorem quadratic_small_root_of_middle (a b c : ℂ) (ha : a ≠ 0)
    (hlarge : 3*‖a‖+‖c‖/3 < ‖b‖) :
    ∃ t : ℂ, ‖t‖ < 1/3 ∧ a+b*t+c*t^2 = 0 := by
  let D0 : ℂ := b^2-4*a*c
  let S : ℂ := D0 ^ ((2 : ℂ)⁻¹)
  have hS : S^2 = b^2-4*a*c := by
    change (D0 ^ ((2 : ℂ)⁻¹))^2 = D0
    exact Complex.cpow_nat_inv_pow D0 (by decide : (2 : ℕ) ≠ 0)
  let x : ℂ := (-b+S)/2
  let y : ℂ := (-b-S)/2
  have hsum : x+y = -b := by dsimp only [x,y]; ring
  have hprod : x*y = a*c := by
    dsimp only [x,y]
    linear_combination -(1/4 : ℂ)*hS
  have hmax : 3*‖a‖ < ‖x‖ ∨ 3*‖a‖ < ‖y‖ := by
    by_contra hn
    have hx : ‖x‖ ≤ 3*‖a‖ := le_of_not_gt (fun h => hn (Or.inl h))
    have hy : ‖y‖ ≤ 3*‖a‖ := le_of_not_gt (fun h => hn (Or.inr h))
    have htri : ‖b‖ ≤ ‖x‖+‖y‖ := by
      have hh := norm_add_le x y
      rw [hsum,norm_neg] at hh
      exact hh
    have hp : ‖x‖*‖y‖ = ‖a‖*‖c‖ := by
      rw [← norm_mul,hprod,norm_mul]
    have hnn := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hh := mul_lt_mul_of_pos_right (hlarge.trans_le htri) (show 0 < 3*‖a‖ by linarith only [hA])
    nlinarith only [hp,hnn,hh]
  have makeRoot (v : ℂ) (hv : 3*‖a‖ < ‖v‖) (he : v^2+b*v+a*c = 0) :
      ∃ t : ℂ, ‖t‖ < 1/3 ∧ a+b*t+c*t^2 = 0 := by
    have hv0 : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) hv
    have hvne : v ≠ 0 := norm_pos_iff.mp hv0
    refine ⟨a/v, ?_, ?_⟩
    · rw [norm_div]
      apply (div_lt_iff₀ hv0).2
      linarith only [hv]
    · field_simp [hvne]
      linear_combination a*he
  rcases hmax with hx | hy
  · apply makeRoot x hx
    linear_combination x*hsum-hprod
  · apply makeRoot y hy
    linear_combination y*hsum-hprod

/-- All three coefficient bounds from the opposite-point saturated fiber.
    In contrast to a zero-fiber estimate, the even part is not discarded. -/
theorem quintic_opposite_pair_bounds (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) (t : ℂ)
    (ht : ‖t‖ < 1) (hroot : P.coeff 1+P.coeff 3*t+P.coeff 5*t^2 = 0) :
    ‖P.coeff 3+t*P.coeff 5‖ ≤ 3*‖P.coeff 2+t*P.coeff 4‖ ∧
    ‖P.coeff 4‖ ≤ 3*‖P.coeff 2+t*P.coeff 4‖ ∧
    ‖P.coeff 5‖ ≤ ‖P.coeff 2+t*P.coeff 4‖ := by
  let q0 := P.coeff 2+t*P.coeff 4
  let q1 := P.coeff 3+t*P.coeff 5
  let Q : Polynomial ℂ := monomial 0 q0+monomial 1 q1+monomial 2 (P.coeff 4)+monomial 3 (P.coeff 5)
  have hQ0 : Q.coeff 0 = q0 := by norm_num [Q,coeff_add,coeff_monomial,Finsupp.single_apply]
  have hQ1 : Q.coeff 1 = q1 := by norm_num [Q,coeff_add,coeff_monomial,Finsupp.single_apply]
  have hQ2 : Q.coeff 2 = P.coeff 4 := by norm_num [Q,coeff_add,coeff_monomial,Finsupp.single_apply]
  have hQ3 : Q.coeff 3 = P.coeff 5 := by norm_num [Q,coeff_add,coeff_monomial,Finsupp.single_apply]
  have h5 : P.coeff 5 ≠ 0 := by
    have hP : P ≠ 0 := by intro he; simp [he] at hd
    have hh : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    change P.coeff P.natDegree ≠ 0 at hh
    rwa [hd] at hh
  have hQd : Q.natDegree = 3 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [hQ3]; exact h5)
    dsimp only [Q]
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · apply Polynomial.natDegree_add_le_of_degree_le
        · exact (Polynomial.natDegree_monomial_le q0).trans (by decide)
        · exact (Polynomial.natDegree_monomial_le q1).trans (by decide)
      · exact (Polynomial.natDegree_monomial_le (P.coeff 4)).trans (by decide)
    · exact Polynomial.natDegree_monomial_le _
  let s : ℂ := t ^ ((2 : ℂ)⁻¹)
  have hs : s^2 = t := Complex.cpow_nat_inv_pow t (by decide : (2 : ℕ) ≠ 0)
  have hsD : s ∈ disk := by
    change ‖s‖ < 1
    by_contra hn
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_gt hn) 2
    rw [one_pow, ← norm_pow, hs] at hh
    exact (not_lt_of_ge hh) ht
  have hnsD : -s ∈ disk := by
    change ‖-s‖ < 1
    rw [norm_neg]
    exact hsD
  have hf : P-C (t*q0) = (X-C s)*(X-C (-s))*Q := by
    apply Polynomial.funext
    intro z
    rw [eval_sub,eval_C,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_sub,eval_X,eval_C]
    rw [Polynomial.eval_eq_sum_range,hd]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,zero_mul,zero_add,pow_one]
    have hpair : (z-s)*(z-(-s)) = z^2-t := by linear_combination -hs
    rw [hpair]
    simp only [Q,eval_add,eval_monomial,q0,q1]
    linear_combination z*hroot
  have hE := bivalent_pair_quotient_exterior P Q hv (t*q0) s (-s) hsD hnsD hf
  have h1 := exterior_polynomial_coeff Q hE 1
  have h2 := exterior_polynomial_coeff Q hE 2
  have h3 := exterior_polynomial_coeff Q hE 3
  rw [hQd,hQ1,hQ0] at h1
  rw [hQd,hQ2,hQ0] at h2
  rw [hQd,hQ3,hQ0] at h3
  norm_num [Nat.choose] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

/-- With a sufficiently small opposite-pair parameter the quotient bounds
    force a third-coefficient estimate stronger than Goodman's target. -/
theorem quintic_small_pair_third (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) (t : ℂ)
    (ht : ‖t‖ ≤ 1/3) (hroot : P.coeff 1+P.coeff 3*t+P.coeff 5*t^2 = 0) :
    ‖P.coeff 3‖ ≤ 4*‖P.coeff 1‖+(10/3)*‖P.coeff 2‖ := by
  obtain ⟨hL,hC,_⟩ := quintic_opposite_pair_bounds P hd h0 hv t (by linarith only [ht]) hroot
  have hU : ‖P.coeff 2+t*P.coeff 4‖ ≤ ‖P.coeff 2‖+‖t‖*‖P.coeff 4‖ := by
    simpa only [norm_mul] using norm_add_le (P.coeff 2) (t*P.coeff 4)
  have hUC := mul_le_mul_of_nonneg_left hC (norm_nonneg t)
  have hscale := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1-3*‖t‖ by linarith only [ht])
  have hA : ‖P.coeff 1‖ = ‖t‖*‖P.coeff 3+t*P.coeff 5‖ := by
    have he : P.coeff 1 = -(t*(P.coeff 3+t*P.coeff 5)) := by linear_combination hroot
    rw [he,norm_neg,norm_mul]
  have hL' : ‖P.coeff 3+t*P.coeff 5‖ ≤ 3*‖P.coeff 1‖+3*‖P.coeff 2‖ := by
    nlinarith only [hU,hUC,hscale,hA]
  have h5 := (bivalent_quintic_three_exterior P hd h0 hv).2.2
  have h5scale := mul_le_mul_of_nonneg_right ht (norm_nonneg (P.coeff 5))
  have htri := norm_sub_le (P.coeff 3+t*P.coeff 5) (t*P.coeff 5)
  rw [add_sub_cancel_right,norm_mul] at htri
  linarith only [hL',h5,h5scale,htri]

/-- A degree-five bound strictly stronger than the Goodman target, with
    no coefficient-region or oddness restriction. -/
theorem bivalent_quintic_third_uniform (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) :
    ‖P.coeff 3‖ ≤ 4*‖P.coeff 1‖+(10/3)*‖P.coeff 2‖ := by
  obtain ⟨h3,_,h5⟩ := bivalent_quintic_three_exterior P hd h0 hv
  by_cases ha : P.coeff 1 = 0
  · rw [ha,norm_zero] at h3 ⊢
    linarith only [h3,norm_nonneg (P.coeff 2)]
  · by_cases hlarge : 3*‖P.coeff 1‖+‖P.coeff 5‖/3 < ‖P.coeff 3‖
    · obtain ⟨t,ht,hroot⟩ := quadratic_small_root_of_middle (P.coeff 1) (P.coeff 3) (P.coeff 5) ha hlarge
      exact quintic_small_pair_third P hd h0 hv t ht.le hroot
    · have hsmall := le_of_not_gt hlarge
      linarith only [h5,hsmall,norm_nonneg (P.coeff 2)]

/-- All degree-five bivalent polynomials, without the balanced/odd restriction. -/
theorem bivalent_quintic_goodman (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) (n : ℕ) (hn : 2 < n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases h : n = 3
  · subst n
    have hD : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [hD]
    have hh := bivalent_quintic_third_uniform P hd h0 hv
    linarith only [hh,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  · exact bivalent_quintic_goodman_from_four P hd h0 hv n (by omega)

end Goodman
end
end
