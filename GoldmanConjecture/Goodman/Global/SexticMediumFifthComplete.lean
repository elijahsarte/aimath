module

public import Goodman.Global.SexticMediumFifth

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem disk_cubic_three_quarters_rows (T : Polynomial ℂ) (hd : T.natDegree = 3)
    (hR : ∀ z ∈ T.roots, ‖z‖ ≤ 1)
    (hsmall : ‖T.coeff 0‖ ≤ (27/64)*‖T.leadingCoeff‖) :
    ‖T.coeff 1‖ ≤ (5/2)*‖T.leadingCoeff‖ ∧
    ‖T.coeff 2‖ ≤ (11/4)*‖T.leadingCoeff‖ := by
  have hT : T ≠ 0 := by intro h; simp [h] at hd
  have hc : T.roots.card = 3 := by rw [IsAlgClosed.card_roots_eq_natDegree,hd]
  obtain ⟨a,b,c,hs⟩ := Multiset.card_eq_three.mp hc
  have ha := hR a (by rw [hs]; simp)
  have hb := hR b (by rw [hs]; simp)
  have hc' := hR c (by rw [hs]; simp)
  let L := T.leadingCoeff
  have hcard : T.roots.card = T.natDegree := hc.trans hd.symm
  have hfac : C L * exteriorRootProduct T.roots = T :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hprod : C L * (X-C a)*(X-C b)*(X-C c) = T := by
    rw [hs] at hfac
    simpa [exteriorRootProduct,mul_assoc] using hfac
  have hexp : T = monomial 3 L + monomial 2 (-(L*(a+b+c))) +
      monomial 1 (L*(a*b+a*c+b*c)) + C (-(L*a*b*c)) := by
    rw [← hprod]
    simp only [← C_mul_X_pow_eq_monomial, map_add, map_mul, map_neg]
    ring
  have h0 : T.coeff 0 = -(L*a*b*c) := by
    rw [hexp]
    norm_num [coeff_add,coeff_monomial,Finsupp.single_apply]
  have h1 : T.coeff 1 = L*(a*b+a*c+b*c) := by
    rw [hexp]
    norm_num [coeff_add,coeff_monomial,Finsupp.single_apply]
  have hL : 0 < ‖L‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hT)
  have hmul : ‖a‖*‖b‖*‖c‖ ≤ 27/64 := by
    rw [h0,norm_neg,norm_mul,norm_mul,norm_mul] at hsmall
    have hh : ‖L‖ * (‖a‖*‖b‖*‖c‖) ≤ ‖L‖ * (27/64) := by
      nlinarith only [hsmall]
    by_contra hn
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hL)
  have hhalf : ‖a‖ ≤ 3/4 ∨ ‖b‖ ≤ 3/4 ∨ ‖c‖ ≤ 3/4 := by
    by_contra hn
    push Not at hn
    obtain ⟨hA,hB,hC⟩ := hn
    have hab := mul_lt_mul_of_pos_right hA (by linarith : 0 < ‖b‖)
    have hab' := mul_lt_mul_of_pos_left hB (by norm_num : (0:ℝ)<3/4)
    have hAB : (9/16:ℝ) < ‖a‖*‖b‖ := by linarith only [hab,hab']
    have habc := mul_lt_mul_of_pos_right hAB (by linarith : 0 < ‖c‖)
    have habc' := mul_lt_mul_of_pos_left hC (by norm_num : (0:ℝ)<9/16)
    linarith only [habc,habc',hmul]
  have htri : ‖a*b+a*c+b*c‖ ≤ ‖a‖*‖b‖+‖a‖*‖c‖+‖b‖*‖c‖ := by
    have h := norm_add_le (a*b+a*c) (b*c)
    have h' := norm_add_le (a*b) (a*c)
    rw [norm_mul] at h
    rw [norm_mul,norm_mul] at h'
    linarith only [h,h']
  have hpair : ∀ (x y : ℂ), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖*‖y‖ ≤ 1 := by
    intro x y hx hy
    simpa using mul_le_mul hx hy (norm_nonneg y) (by norm_num : (0:ℝ)≤1)
  have hhalfPair : ∀ (x y : ℂ), ‖x‖ ≤ 3/4 → ‖y‖ ≤ 1 → ‖x‖*‖y‖ ≤ 3/4 := by
    intro x y hx hy
    simpa using mul_le_mul hx hy (norm_nonneg y) (by norm_num : (0:ℝ)≤3/4)
  have hsum : ‖a*b+a*c+b*c‖ ≤ 5/2 := by
    rcases hhalf with h | h | h
    · linarith only [htri,hhalfPair a b h hb,hhalfPair a c h hc',hpair b c hb hc']
    · have hh := hhalfPair b a h ha
      rw [mul_comm ‖b‖ ‖a‖] at hh
      linarith only [htri,hh,hpair a c ha hc',hhalfPair b c h hc']
    · have hh := hhalfPair c a h ha
      have hh' := hhalfPair c b h hb
      rw [mul_comm ‖c‖ ‖a‖] at hh
      rw [mul_comm ‖c‖ ‖b‖] at hh'
      linarith only [htri,hh,hh',hpair a b ha hb]
  have h2 : T.coeff 2 = -(L*(a+b+c)) := by
    rw [hexp]
    norm_num [coeff_add,coeff_monomial,Finsupp.single_apply]
  have htri2 : ‖a+b+c‖ ≤ ‖a‖+‖b‖+‖c‖ := by
    have h := norm_add_le (a+b) c
    have h' := norm_add_le a b
    linarith only [h,h']
  have hs2 : ‖a+b+c‖ ≤ 11/4 := by
    rcases hhalf with h | h | h <;> linarith only [htri2,ha,hb,hc',h]
  constructor
  · rw [h1,norm_mul]
    have h := mul_le_mul_of_nonneg_left hsum (norm_nonneg L)
    linarith only [h]
  · rw [h2,norm_neg,norm_mul]
    have h := mul_le_mul_of_nonneg_left hs2 (norm_nonneg L)
    linarith only [h]

theorem exterior_quartic_large_cubic_rows (Q : Polynomial ℂ) (hd : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hs : ‖Q.coeff 3‖ ≤ (27/16)*‖Q.coeff 0‖) :
    ‖Q.coeff 2‖ ≤ (5)*‖Q.coeff 0‖ ∧ 3*‖Q.coeff 1‖ ≤ (11)*‖Q.coeff 0‖ := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨hdR,hR⟩ := exterior_reflect_closed Q hQ hE
  let R := Polynomial.reflect Q.natDegree Q
  have hdR' : R.natDegree = 4 := hdR.trans hd
  have hRne : R ≠ 0 := by intro h; rw [h,natDegree_zero] at hdR'; omega
  have hRpos : 0 < R.degree := by rw [degree_eq_natDegree hRne,hdR']; norm_num
  have hdD : R.derivative.natDegree = 3 := by rw [Polynomial.natDegree_derivative,hdR']
  have hD0 : R.derivative.coeff 0 = Q.coeff 3 := by
    rw [coeff_derivative]
    have hr : R.coeff 1 = Q.coeff 3 := by
      dsimp only [R]
      rw [reflect_coeff_in_range Q Q.natDegree 1 (by omega),hd]
    norm_num [hr]
  have hD1 : R.derivative.coeff 1 = 2*Q.coeff 2 := by
    rw [coeff_derivative]
    have hr : R.coeff 2 = Q.coeff 2 := by
      dsimp only [R]
      rw [reflect_coeff_in_range Q Q.natDegree 2 (by omega),hd]
    calc
      _ = Q.coeff 2 * 2 := by norm_num [hr]
      _ = _ := mul_comm _ _
  have hD2 : R.derivative.coeff 2 = 3*Q.coeff 1 := by
    rw [coeff_derivative]
    have hr : R.coeff 3 = Q.coeff 1 := by
      dsimp only [R]
      rw [reflect_coeff_in_range Q Q.natDegree 3 (by omega),hd]
    calc
      _ = Q.coeff 1 * 3 := by norm_num [hr]
      _ = _ := mul_comm _ _
  have hDL : R.derivative.leadingCoeff = 4*Q.coeff 0 := by
    change R.derivative.coeff R.derivative.natDegree = _
    rw [hdD,coeff_derivative]
    have hr : R.coeff 4 = Q.coeff 0 := by
      dsimp only [R]
      rw [reflect_coeff_in_range Q Q.natDegree 4 (by omega),hd]
    calc
      _ = Q.coeff 0 * 4 := by norm_num [hr]
      _ = _ := mul_comm _ _
  have hroots : ∀ z ∈ R.derivative.roots, ‖z‖ ≤ 1 := by
    intro z hz
    have hz' : z ∈ R.derivative.rootSet ℂ := Polynomial.mem_rootSet.mpr
      ⟨derivative_ne_zero.mpr (by omega),by simpa using isRoot_of_mem_roots hz⟩
    exact derivative_roots_closed_disk R hRpos hR hz'
  have hsmall : ‖R.derivative.coeff 0‖ ≤ (27/64)*‖R.derivative.leadingCoeff‖ := by
    rw [hD0,hDL,norm_mul]
    norm_num
    linarith only [hs]
  obtain ⟨h,h'⟩ := disk_cubic_three_quarters_rows R.derivative hdD hroots hsmall
  rw [hD1,hDL,norm_mul,norm_mul] at h
  rw [hD2,hDL,norm_mul,norm_mul] at h'
  norm_num at h h'
  constructor
  · linarith only [h]
  · linarith only [h']

theorem bivalent_sextic_medium_fifth_fourth (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hsmall : ‖P.coeff 5‖ ≤ ‖P.coeff 1‖+‖P.coeff 2‖/7) :
    ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  by_cases hbala : ‖P.coeff 1‖ ≤ ‖P.coeff 2‖
  · exact bivalent_sextic_fourth_pair_region P hd h0 hv hbala
  · have hbal : ‖P.coeff 2‖ ≤ ‖P.coeff 1‖ := le_of_lt (lt_of_not_ge hbala)
    have hP : P ≠ 0 := by intro h; simp [h] at hd
    have hb : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    have hthird := bivalent_sextic_medium_fifth_third P hd h0 hv hsmall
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
      have hU := norm_nonneg u
      have hQ0 := norm_nonneg (Q.coeff 0)
      have h1 := norm_nonneg (P.coeff 1)
      have h2 := norm_nonneg (P.coeff 2)
      have hQ1 := exterior_polynomial_coeff Q hE 1
      have hQ2 := exterior_polynomial_coeff Q hE 2
      have hQ3 := exterior_polynomial_coeff Q hE 3
      have hQ4 := exterior_polynomial_coeff Q hE 4
      rw [hdeg] at hQ1 hQ2 hQ3 hQ4
      norm_num [Nat.choose] at hQ1 hQ2 hQ3 hQ4
      have htail := norm_sub_le (Q.coeff 2) (u*Q.coeff 3)
      rw [← hc.2 2,norm_mul] at htail
      rw [hb]
      by_cases hfar : 1/2 ≤ ‖u‖
      · have hh := mul_le_mul_of_nonneg_right hfar hQ0
        have hh' := mul_le_mul_of_nonneg_left hQ3 hU
        nlinarith only [hh,hh',hA,hQ2,htail,h2]
      · have hnear : ‖u‖ ≤ 1/2 := le_of_lt (lt_of_not_ge hfar)
        have he3 : Q.coeff 3 = P.coeff 5+u*Q.coeff 4 := by rw [hc.2 3]; ring
        have hq3 := norm_add_le (P.coeff 5) (u*Q.coeff 4)
        rw [← he3,norm_mul] at hq3
        have hq3' : ‖Q.coeff 3‖ ≤ ‖P.coeff 5‖+‖P.coeff 1‖ := by
          nlinarith only [hq3,mul_le_mul_of_nonneg_left hQ4 hU,hA]
        have hB := norm_sub_le (Q.coeff 0) (u*Q.coeff 1)
        rw [← hc.2 0,norm_mul] at hB
        have htail' : ‖P.coeff 4‖ ≤ ‖Q.coeff 2‖+‖u‖*‖P.coeff 5‖+‖u‖*‖P.coeff 1‖ := by
          nlinarith only [htail,mul_le_mul_of_nonneg_left hq3' hU]
        have hTE := mul_le_mul_of_nonneg_left hsmall hU
        have hB' : ‖P.coeff 2‖ ≤ ‖Q.coeff 0‖+4*‖P.coeff 1‖ := by
          nlinarith only [hB,mul_le_mul_of_nonneg_left hQ1 hU,hA]
        by_cases hmid : ‖u‖ ≤ 3/8
        · have hs : ‖Q.coeff 3‖ ≤ (32/27)*‖Q.coeff 0‖ := by
            nlinarith only [hq3',hsmall,hB',hA,mul_le_mul_of_nonneg_right hmid hQ0,hQ0]
          have hbetter := (exterior_quartic_medium_cubic_rows Q hdeg hE hs).1
          by_cases ht : ‖u‖ ≤ 31/100
          · have he0 : Q.coeff 0 = P.coeff 2+u*P.coeff 3+u*(u*Q.coeff 2) := by
              have ha := hc.2 0
              have hb' := hc.2 1
              linear_combination -ha-u*hb'
            have htri := norm_add_le (P.coeff 2+u*P.coeff 3) (u*(u*Q.coeff 2))
            have htri' := norm_add_le (P.coeff 2) (u*P.coeff 3)
            rw [← he0,norm_mul,norm_mul] at htri
            rw [norm_mul] at htri'
            have hsq := mul_le_mul_of_nonneg_left hbetter (mul_nonneg hU hU)
            have hbase : ‖Q.coeff 0‖ ≤ ‖P.coeff 2‖+‖u‖*‖P.coeff 3‖+(14/3)*‖u‖*‖P.coeff 1‖ := by
              nlinarith only [htri,htri',hsq,congrArg (fun x : ℝ => ‖u‖*x) hA]
            have hthird' := mul_le_mul_of_nonneg_left hthird hU
            have hta := mul_le_mul_of_nonneg_right ht h1
            have htb := mul_le_mul_of_nonneg_right ht h2
            nlinarith only [hbase,hthird',hta,htb,hbetter,htail',hTE,h1,h2,hbal]
          · have hh := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge ht)) hQ0
            have hta := mul_le_mul_of_nonneg_right hmid h1
            have htb := mul_le_mul_of_nonneg_right hmid h2
            nlinarith only [hh,hta,htb,hA,hbetter,htail',hTE,h1,h2]
        · have hs : ‖Q.coeff 3‖ ≤ (27/16)*‖Q.coeff 0‖ := by
            nlinarith only [hq3',hsmall,hB',hA,mul_le_mul_of_nonneg_right hnear hQ0,hQ0]
          have hbetter := (exterior_quartic_large_cubic_rows Q hdeg hE hs).1
          have hh := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hmid)) hQ0
          have hta := mul_le_mul_of_nonneg_right hnear h1
          have htb := mul_le_mul_of_nonneg_right hnear h2
          nlinarith only [hh,hta,htb,hA,hbetter,htail',hTE,h1,h2]

theorem bivalent_sextic_medium_fifth_goodman (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hsmall : ‖P.coeff 5‖ ≤ ‖P.coeff 1‖+‖P.coeff 2‖/7) (n : ℕ) (hn : 2 < n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases h : n = 3
  · subst n
    exact bivalent_sextic_medium_fifth_goodman_third P hd h0 hv hsmall
  · by_cases h' : n = 4
    · subst n
      exact bivalent_sextic_medium_fifth_fourth P hd h0 hv hsmall
    · exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
