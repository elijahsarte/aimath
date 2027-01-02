module

public import Goodman.Global.SimpleZeroPolar
public import Goodman.Global.ExteriorFourthNewton

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A linear fourth-coefficient estimate on the small-first-coefficient region. -/
theorem exterior_fourth_small_first_linear (Q : Polynomial ℂ)
    (hd : Q.natDegree ≤ 8) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hs : ‖Q.coeff 1‖ ≤ 2*‖Q.coeff 0‖) : ‖Q.coeff 4‖ ≤ 10*‖Q.coeff 0‖+7*‖Q.coeff 1‖ := by
  let U := ‖Q.coeff 0‖
  let B := ‖Q.coeff 1‖
  let N := 2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2
  let M := exteriorNewtonThree Q
  let K := exteriorNewtonFour Q
  have hU : 0 ≤ U := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  change B ≤ 2*U at hs
  by_cases hz : U = 0
  · have h := exterior_polynomial_coeff Q hE 4
    change ‖Q.coeff 4‖ ≤ (Q.natDegree.choose 4 : ℝ)*U at h
    change ‖Q.coeff 4‖ ≤ 10*U+7*B
    rw [hz,mul_zero] at h
    linarith only [h,hz,hB]
  have hu : 0 < U := lt_of_le_of_ne hU (Ne.symm hz)
  have hD : (Q.natDegree : ℝ) ≤ 8 := by exact_mod_cast hd
  have hN : ‖N‖ ≤ 8*U^2 := (exterior_second_newton Q hE).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))
  have hM : ‖M‖ ≤ 8*U^3 := (exterior_third_newton Q hE).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))
  have hK : ‖K‖ ≤ 8*U^4 := (exterior_fourth_newton Q hE).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))
  have he : 24*Q.coeff 0^3*Q.coeff 4 = Q.coeff 1^4+6*Q.coeff 1^2*N+3*N^2+8*Q.coeff 1*M+6*K := by
    dsimp only [N,M,K,exteriorNewtonThree,exteriorNewtonFour]
    ring
  have htri := norm_add_le (Q.coeff 1^4+6*Q.coeff 1^2*N+3*N^2+8*Q.coeff 1*M) (6*K)
  rw [← he] at htri
  have ht1 := norm_add_le (Q.coeff 1^4+6*Q.coeff 1^2*N+3*N^2) (8*Q.coeff 1*M)
  have ht2 := norm_add_le (Q.coeff 1^4+6*Q.coeff 1^2*N) (3*N^2)
  have ht3 := norm_add_le (Q.coeff 1^4) (6*Q.coeff 1^2*N)
  simp only [norm_mul,norm_pow] at htri ht1 ht2 ht3
  norm_num at htri ht1 ht2 ht3
  change 24*U^3*‖Q.coeff 4‖ ≤ _ at htri
  change _ ≤ _ + 8*B*‖M‖ at ht1
  change _ ≤ _ + 3*‖N‖^2 at ht2
  change _ ≤ B^4+6*B^2*‖N‖ at ht3
  have hsq : B^2 ≤ 4*U^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2*U+B by positivity)]
  have hsq' := mul_le_mul_of_nonneg_right hs hB
  have hsq'' : B^2 ≤ 2*U*B := by nlinarith only [hsq']
  have hp4' := mul_le_mul hsq hsq'' (by positivity : 0 ≤ B^2) (by positivity : 0 ≤ 4*U^2)
  have hp4 : B^4 ≤ 8*U^3*B := by nlinarith only [hp4']
  have hBN := mul_le_mul hsq'' hN (norm_nonneg N) (show 0 ≤ 2*U*B by positivity)
  have hNN : ‖N‖^2 ≤ 64*U^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ 8*U^2+‖N‖ by positivity)]
  have hBM := mul_le_mul_of_nonneg_left hM hB
  change ‖Q.coeff 4‖ ≤ 10*U+7*B
  by_contra hn
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show 0 < U^3 by positivity)
  nlinarith only [htri,ht1,ht2,ht3,hp4,hBN,hNN,hBM,hK,hlt]

/-- All valence-two Goodman rows for a simple zero with an exterior
    quotient of polar degree at most seven, with no bound on total degree. -/
theorem simple_zero_seven_polar_goodman (P Q : Polynomial ℂ)
    (hf : P = X*Q) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hm : (exteriorPolar Q).natDegree ≤ 7) (n : ℕ) (hn : 2 < n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases hd : Q.natDegree ≤ 8
  · exact simple_zero_degree_nine_goodman P Q hd hf hE n hn
  let S := exteriorPolar Q
  let d : ℝ := Q.natDegree
  let U := ‖Q.coeff 0‖
  let B := ‖Q.coeff 1‖
  have hd9 : 9 ≤ Q.natDegree := by omega
  have hd' : (9 : ℝ) ≤ d := by
    dsimp only [d]
    exact_mod_cast hd9
  have hS : ∀ z ∈ S.roots, 1 ≤ ‖z‖ := exterior_polar_roots Q (by omega) hE
  have hm' : (S.natDegree : ℝ) ≤ 7 := by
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
  have hs4 : ‖S.coeff 4‖ = (d-4)*‖Q.coeff 4‖ := by simpa using hs 4 (by omega)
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
    have hA := mul_le_mul_of_nonneg_right (show 7*d ≤ 10*(d-2) by linarith only [hd']) hU
    have hB' := mul_le_mul_of_nonneg_right (show 7*(d-1) ≤ 8*(d-2) by linarith only [hd']) hB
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
      by_cases hb : B ≤ 4*U
      · have hsmall : ‖S.coeff 1‖ ≤ 4*‖S.coeff 0‖ := by
          rw [hs0,hs1]
          have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ d-1 by linarith only [hd'])
          nlinarith only [hh,hU]
        have hh := exterior_third_four_radius_bound S hS hsmall
        rw [hs0,hs1,hs3] at hh
        have hA := mul_le_mul_of_nonneg_right (show 2*(S.natDegree : ℝ) ≤ 14 by linarith only [hm']) (show 0 ≤ d*U from mul_nonneg (by linarith only [hd']) hU)
        have hC := mul_le_mul_of_nonneg_right (show 3*(S.natDegree : ℝ)+16 ≤ 37 by linarith only [hm']) (show 0 ≤ (d-1)*B from mul_nonneg (by linarith only [hd']) hB)
        have hA' := mul_le_mul_of_nonneg_right (show 14*d ≤ 96*(d-3) by linarith only [hd']) hU
        have hB' := mul_le_mul_of_nonneg_right (show 37*(d-1) ≤ 60*(d-3) by linarith only [hd']) hB
        by_contra hn'
        have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hn') (show 0 < 6*(d-3) by linarith only [hd'])
        nlinarith only [hh,hA,hC,hA',hB',ht]
      · have hh := exterior_polar_nonleading_bound Q hE 3 (by omega)
        have hchoose : (((exteriorPolar Q).natDegree+1).choose 3 : ℝ) ≤ 56 := by
          exact_mod_cast (show ((exteriorPolar Q).natDegree+1).choose 3 ≤ 56 from
            (Nat.choose_le_choose 3 (show (exteriorPolar Q).natDegree+1 ≤ 8 by omega)).trans (by decide))
        have hscale := mul_le_mul_of_nonneg_right hchoose hU
        change ‖Q.coeff 3‖ ≤ (((exteriorPolar Q).natDegree+1).choose 3 : ℝ)*U at hh
        linarith only [hh,hscale,lt_of_not_ge hb]
    · by_cases h5 : n = 5
      · subst n
        rw [hrow,hc 0,hc 1,hc 4]
        norm_num [D,Nat.factorial]
        change ‖Q.coeff 4‖ ≤ 35*U+20*B
        by_cases hb : B ≤ 2*U
        · have hsmall : ‖S.coeff 1‖ ≤ 2*‖S.coeff 0‖ := by
            rw [hs0,hs1]
            have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ d-1 by linarith only [hd'])
            nlinarith only [hh,hU]
          have hSdeg : S.natDegree ≤ 8 := by change (exteriorPolar Q).natDegree ≤ 8; omega
          have hh := exterior_fourth_small_first_linear S hSdeg hS hsmall
          rw [hs0,hs1,hs4] at hh
          have ha := mul_le_mul_of_nonneg_right (show 10*d ≤ 35*(d-4) by linarith only [hd']) hU
          have hb' := mul_le_mul_of_nonneg_right (show 7*(d-1) ≤ 20*(d-4) by linarith only [hd']) hB
          by_contra hn'
          have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hn') (show 0 < d-4 by linarith only [hd'])
          nlinarith only [hh,ha,hb',ht]
        · have hh := exterior_polar_nonleading_bound Q hE 4 (by omega)
          have hchoose : (((exteriorPolar Q).natDegree+1).choose 4 : ℝ) ≤ 70 := by
            exact_mod_cast (show ((exteriorPolar Q).natDegree+1).choose 4 ≤ 70 from
              (Nat.choose_le_choose 4 (show (exteriorPolar Q).natDegree+1 ≤ 8 by omega)).trans (by decide))
          have hscale := mul_le_mul_of_nonneg_right hchoose hU
          change ‖Q.coeff 4‖ ≤ (((exteriorPolar Q).natDegree+1).choose 4 : ℝ)*U at hh
          linarith only [hh,hscale,lt_of_not_ge hb,hU]
      · have hn6 : 6 ≤ n := by omega
        let j := n-1
        have hj : j+1 = n := by dsimp [j]; omega
        have hw : ((8 : ℕ).choose j : ℝ) ≤ D 2 1 n := by
          by_cases h6 : n = 6
          · have hj5 : j = 5 := by dsimp [j]; omega
            rw [h6,hj5]
            norm_num [D,Nat.factorial,Nat.choose]
          · have hh : ((8 : ℕ).choose j : ℝ) ≤ 70 := by
              exact_mod_cast (show (8 : ℕ).choose j ≤ 70 from (Nat.choose_le_middle j 8).trans (by decide))
            have hw := d_target_mono 2 1 7 n (by decide) (by decide) (by decide) (by omega)
            have he : D 2 1 7 = 105 := by norm_num [D,Nat.factorial]
            rw [he] at hw
            linarith only [hh,hw]
        have hw1 : (1 : ℝ) ≤ D 2 1 n := by
          have hh := d_first_ge_linear 2 1 (by decide) (by decide)
          have ht := d_target_mono 2 1 3 n (by decide) (by decide) (by decide) (by omega)
          norm_num at hh
          linarith only [hh,ht]
        have hh : ‖Q.coeff j‖ ≤ D 2 1 n*U := by
          by_cases hJ : j < Q.natDegree
          · have h := exterior_polar_nonleading_bound Q hE j hJ
            have hc : (((exteriorPolar Q).natDegree+1).choose j : ℝ) ≤ ((8 : ℕ).choose j : ℝ) := by
              exact_mod_cast Nat.choose_le_choose j (show (exteriorPolar Q).natDegree+1 ≤ 8 by omega)
            exact h.trans (mul_le_mul_of_nonneg_right (hc.trans hw) hU)
          · by_cases he : j = Q.natDegree
            · have h := exterior_polynomial_coeff Q hE j
              rw [← he,Nat.choose_self,Nat.cast_one,one_mul] at h
              exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 hU)
            · rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < j by omega),norm_zero]
              exact mul_nonneg (d_nonneg 2 1 n (by decide) hn) hU
        have heval : P.coeff n = Q.coeff j := by simpa only [hj] using hc j
        rw [hrow,hc 0,hc 1,heval]
        have hnonneg := mul_nonneg (d_nonneg 2 2 n (by decide) hn) hB
        change ‖Q.coeff j‖ ≤ D 2 1 n*U+D 2 2 n*B
        linarith only [hh,hnonneg]

end Goodman
end
end
