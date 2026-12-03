module

public import Goodman.Global.SaturatedPolarGap
public import Goodman.Global.ExteriorThirdNewton

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- In an exterior polynomial of polar degree at most six, every
    coefficient is bounded by 35 times the constant coefficient. -/
theorem exterior_small_polar_uniform (Q : Polynomial ℂ)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hm : (exteriorPolar Q).natDegree ≤ 6)
    (j : ℕ) : ‖Q.coeff j‖ ≤ 35*‖Q.coeff 0‖ := by
  by_cases hj : j < Q.natDegree
  · have hh := exterior_polar_nonleading_bound Q hE j hj
    have hchoose : (((exteriorPolar Q).natDegree+1).choose j : ℝ) ≤ 35 := by
      exact_mod_cast (show ((exteriorPolar Q).natDegree+1).choose j ≤ 35 from
        (Nat.choose_le_choose j (show (exteriorPolar Q).natDegree+1 ≤ 7 by omega)).trans
          ((Nat.choose_le_middle j 7).trans (by decide)))
    exact hh.trans (mul_le_mul_of_nonneg_right hchoose (norm_nonneg _))
  · by_cases he : j = Q.natDegree
    · have hh := exterior_polynomial_coeff Q hE j
      rw [← he,Nat.choose_self,Nat.cast_one,one_mul] at hh
      linarith only [hh,norm_nonneg (Q.coeff 0)]
    · rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < j by omega),norm_zero]
      positivity

/-- All valence-two Goodman rows for a simple zero with an exterior
    quotient of bounded polar degree, with no bound on total degree. -/
theorem simple_zero_small_polar_goodman (P Q : Polynomial ℂ)
    (hf : P = X*Q) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hm : (exteriorPolar Q).natDegree ≤ 6) (n : ℕ) (hn : 2 < n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases hd : Q.natDegree ≤ 7
  · exact simple_zero_degree_eight_goodman P Q hd hf hE n hn
  let S := exteriorPolar Q
  let d : ℝ := Q.natDegree
  let U := ‖Q.coeff 0‖
  let B := ‖Q.coeff 1‖
  have hd8 : 8 ≤ Q.natDegree := by omega
  have hd' : (8 : ℝ) ≤ d := by
    dsimp only [d]
    exact_mod_cast hd8
  have hS : ∀ z ∈ S.roots, 1 ≤ ‖z‖ := exterior_polar_roots Q (by omega) hE
  have hm' : (S.natDegree : ℝ) ≤ 6 := by
    dsimp only [S]
    exact_mod_cast hm
  have hs (j : ℕ) (hj : j < Q.natDegree) :
      ‖S.coeff j‖ = (d-(j : ℝ))*‖Q.coeff j‖ := by
    change ‖(exteriorPolar Q).coeff j‖ = _
    rw [exterior_polar_coeff Q j hj,norm_mul,Complex.norm_natCast,Nat.cast_sub (by omega : j ≤ Q.natDegree)]
  have hs0 : ‖S.coeff 0‖ = d*U := by simpa only [Nat.cast_zero,sub_zero] using hs 0 (by omega)
  have hs1 : ‖S.coeff 1‖ = (d-1)*B := by simpa only [Nat.cast_one] using hs 1 (by omega)
  have hs2 : ‖S.coeff 2‖ = (d-2)*‖Q.coeff 2‖ := by simpa using hs 2 (by omega)
  have hs3 : ‖S.coeff 3‖ = (d-3)*‖Q.coeff 3‖ := by simpa using hs 3 (by omega)
  have hU : 0 ≤ U := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hc (j : ℕ) : P.coeff (j+1) = Q.coeff j := by rw [hf,coeff_X_mul]
  have hrow : bound 2 n P.coeff = D 2 1 n*‖P.coeff 1‖+D 2 2 n*‖P.coeff 2‖ := by
    norm_num [bound,Finset.sum_range_succ]
  by_cases h3 : n = 3
  · subst n
    have hh := exterior_second_two_coefficient_bound S hS
    rw [hs0,hs1,hs2] at hh
    have hscale := mul_le_mul_of_nonneg_right hm' (show 0 ≤ d*U+(d-1)*B from add_nonneg (mul_nonneg (by linarith only [hd']) hU) (mul_nonneg (by linarith only [hd']) hB))
    have hA := mul_le_mul_of_nonneg_right (show 6*d ≤ 10*(d-2) by linarith only [hd']) hU
    have hB' := mul_le_mul_of_nonneg_right (show 6*(d-1) ≤ 8*(d-2) by linarith only [hd']) hB
    rw [hrow,hc 0,hc 1,hc 2]
    norm_num [D,Nat.factorial]
    change ‖Q.coeff 2‖ ≤ 5*U+4*B
    by_contra hn'
    have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hn') (show 0 < 2*(d-2) by linarith only [hd'])
    nlinarith only [hh,hscale,hA,hB',ht]
  · by_cases h4 : n = 4
    · subst n
      rw [hrow,hc 0,hc 1,hc 3]
      norm_num [D,Nat.factorial]
      change ‖Q.coeff 3‖ ≤ 16*U+10*B
      by_cases hb : B ≤ 2*U
      · have hsmall : ‖S.coeff 1‖ ≤ 2*‖S.coeff 0‖ := by
          rw [hs0,hs1]
          have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ d-1 by linarith only [hd'])
          nlinarith only [hh,hU]
        have hh := exterior_third_two_coefficient_bound S hS hsmall
        rw [hs0,hs1,hs3] at hh
        have hA := mul_le_mul_of_nonneg_right (show 2*(S.natDegree : ℝ) ≤ 12 by linarith only [hm']) (show 0 ≤ d*U from mul_nonneg (by linarith only [hd']) hU)
        have hC := mul_le_mul_of_nonneg_right (show 3*(S.natDegree : ℝ)+4 ≤ 22 by linarith only [hm']) (show 0 ≤ (d-1)*B from mul_nonneg (by linarith only [hd']) hB)
        have hA' := mul_le_mul_of_nonneg_right (show 12*d ≤ 96*(d-3) by linarith only [hd']) hU
        have hB' := mul_le_mul_of_nonneg_right (show 22*(d-1) ≤ 60*(d-3) by linarith only [hd']) hB
        by_contra hn'
        have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hn') (show 0 < 6*(d-3) by linarith only [hd'])
        nlinarith only [hh,hA,hC,hA',hB',ht]
      · have hh := exterior_small_polar_uniform Q hE hm 3
        change ‖Q.coeff 3‖ ≤ 35*U at hh
        linarith only [hh,lt_of_not_ge hb,hU]
    · have hn5 : 5 ≤ n := by omega
      have hh := exterior_small_polar_uniform Q hE hm (n-1)
      have hw := d_target_mono 2 1 5 n (by decide) (by decide) (by decide) hn5
      have he : D 2 1 5 = 35 := by norm_num [D,Nat.factorial]
      rw [he] at hw
      have hscale := mul_le_mul_of_nonneg_right hw hU
      have hnonneg := mul_nonneg (d_nonneg 2 2 n (by decide) hn) hB
      have heval : P.coeff n = Q.coeff (n-1) := by
        simpa only [show n-1+1 = n by omega] using hc (n-1)
      rw [hrow,hc 0,hc 1,heval]
      change ‖Q.coeff (n-1)‖ ≤ D 2 1 n*U+D 2 2 n*B
      linarith only [hh,hscale,hnonneg]

end Goodman
end
end
