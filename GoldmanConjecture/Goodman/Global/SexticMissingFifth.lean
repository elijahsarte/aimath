module

public import Goodman.Global.ExteriorPolar
public import Goodman.Global.ZeroFiberSextic

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A cubic with disk roots and small constant term has one root of
    modulus at most one half; its linear coefficient is correspondingly
    bounded by twice the leading coefficient. -/
theorem disk_cubic_small_constant_rows (T : Polynomial ℂ) (hd : T.natDegree = 3)
    (hR : ∀ z ∈ T.roots, ‖z‖ ≤ 1)
    (hsmall : ‖T.coeff 0‖ ≤ ‖T.leadingCoeff‖ / 8) :
    ‖T.coeff 1‖ ≤ 2*‖T.leadingCoeff‖ ∧
    ‖T.coeff 2‖ ≤ (5/2)*‖T.leadingCoeff‖ := by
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
  have hmul : ‖a‖*‖b‖*‖c‖ ≤ 1/8 := by
    rw [h0,norm_neg,norm_mul,norm_mul,norm_mul] at hsmall
    have hh : ‖L‖ * (‖a‖*‖b‖*‖c‖) ≤ ‖L‖ * (1/8) := by
      nlinarith only [hsmall]
    by_contra hn
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hL)
  have hhalf : ‖a‖ ≤ 1/2 ∨ ‖b‖ ≤ 1/2 ∨ ‖c‖ ≤ 1/2 := by
    by_contra hn
    push Not at hn
    obtain ⟨hA,hB,hC⟩ := hn
    have hab := mul_lt_mul_of_pos_right hA (by linarith : 0 < ‖b‖)
    have hab' := mul_lt_mul_of_pos_left hB (by norm_num : (0:ℝ)<1/2)
    have hAB : (1/4:ℝ) < ‖a‖*‖b‖ := by linarith only [hab,hab']
    have habc := mul_lt_mul_of_pos_right hAB (by linarith : 0 < ‖c‖)
    have habc' := mul_lt_mul_of_pos_left hC (by norm_num : (0:ℝ)<1/4)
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
  have hhalfPair : ∀ (x y : ℂ), ‖x‖ ≤ 1/2 → ‖y‖ ≤ 1 → ‖x‖*‖y‖ ≤ 1/2 := by
    intro x y hx hy
    simpa using mul_le_mul hx hy (norm_nonneg y) (by norm_num : (0:ℝ)≤1/2)
  have hsum : ‖a*b+a*c+b*c‖ ≤ 2 := by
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
  have hs2 : ‖a+b+c‖ ≤ 5/2 := by
    rcases hhalf with h | h | h <;> linarith only [htri2,ha,hb,hc',h]
  constructor
  · rw [h1,norm_mul]
    have h := mul_le_mul_of_nonneg_left hsum (norm_nonneg L)
    linarith only [h]
  · rw [h2,norm_neg,norm_mul]
    have h := mul_le_mul_of_nonneg_left hs2 (norm_nonneg L)
    linarith only [h]

/-- Retain the original second symmetric-sum bound. -/
theorem disk_cubic_small_constant (T : Polynomial ℂ) (hd : T.natDegree = 3)
    (hR : ∀ z ∈ T.roots, ‖z‖ ≤ 1)
    (hsmall : ‖T.coeff 0‖ ≤ ‖T.leadingCoeff‖ / 8) :
    ‖T.coeff 1‖ ≤ 2*‖T.leadingCoeff‖ :=
  (disk_cubic_small_constant_rows T hd hR hsmall).1

/-- A quartic exterior polynomial with a small cubic coefficient has a
    sharper second coefficient bound, by the disk-cubic lemma. -/
theorem exterior_quartic_small_cubic_rows (Q : Polynomial ℂ) (hd : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hs : ‖Q.coeff 3‖ ≤ ‖Q.coeff 0‖/2) :
    ‖Q.coeff 2‖ ≤ 4*‖Q.coeff 0‖ ∧ 3*‖Q.coeff 1‖ ≤ 10*‖Q.coeff 0‖ := by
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
  have hsmall : ‖R.derivative.coeff 0‖ ≤ ‖R.derivative.leadingCoeff‖/8 := by
    rw [hD0,hDL,norm_mul]
    norm_num
    linarith only [hs]
  obtain ⟨h,h'⟩ := disk_cubic_small_constant_rows R.derivative hdD hroots hsmall
  rw [hD1,hDL,norm_mul,norm_mul] at h
  rw [hD2,hDL,norm_mul,norm_mul] at h'
  norm_num at h h'
  constructor
  · linarith only [h]
  · linarith only [h']

theorem exterior_quartic_small_cubic (Q : Polynomial ℂ) (hd : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hs : ‖Q.coeff 3‖ ≤ ‖Q.coeff 0‖/2) : ‖Q.coeff 2‖ ≤ 4*‖Q.coeff 0‖ :=
  (exterior_quartic_small_cubic_rows Q hd hE hs).1

/-- All bivalent sextics with a5=0 satisfy the fourth-coefficient Goodman
    row. The zero-fiber split handles all possible interior zeros. -/
theorem bivalent_sextic_missing_fifth_fourth (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (h5 : P.coeff 5 = 0) (hv : AtMostValent 2 P.eval) :
    ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hb : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  have hthird := bivalent_sextic_missing_fifth_third P hd h0 h5 hv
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
    have hq3 : Q.coeff 3 = u*Q.coeff 4 := by
      have h := hc.2 3
      rw [h5] at h
      exact sub_eq_zero.mp h.symm
    have hQ2 := exterior_polynomial_coeff Q hE 2
    have hQ4 := exterior_polynomial_coeff Q hE 4
    rw [hdeg] at hQ2 hQ4
    norm_num [Nat.choose] at hQ2 hQ4
    have htail := norm_sub_le (Q.coeff 2) (u*(u*Q.coeff 4))
    have he4 : P.coeff 4 = Q.coeff 2-u*(u*Q.coeff 4) := by rw [hc.2 2,hq3]
    rw [← he4,norm_mul,norm_mul] at htail
    have hs4 := mul_le_mul_of_nonneg_left hQ4 (mul_nonneg (norm_nonneg u) (norm_nonneg u))
    have htail' : ‖P.coeff 4‖ ≤ ‖Q.coeff 2‖+‖u‖*‖P.coeff 1‖ := by
      nlinarith only [htail,hs4,congrArg (fun x : ℝ => ‖u‖*x) hA]
    have hU := norm_nonneg u
    have hQ0 := norm_nonneg (Q.coeff 0)
    have h1 := norm_nonneg (P.coeff 1)
    have h2 := norm_nonneg (P.coeff 2)
    rw [hb]
    by_cases hfar : 1/2 ≤ ‖u‖
    · have hh := mul_le_mul_of_nonneg_right hfar hQ0
      have hh' := mul_le_mul_of_nonneg_right hu.le h1
      nlinarith only [hh,hh',hA,hQ2,htail',h2]
    · have hnear : ‖u‖ ≤ 1/2 := le_of_lt (lt_of_not_ge hfar)
      have hq3n := congrArg norm hq3
      rw [norm_mul] at hq3n
      have hs := mul_le_mul_of_nonneg_left hQ4 hU
      have hs' := mul_le_mul_of_nonneg_right hnear hQ0
      have hsmall : ‖Q.coeff 3‖ ≤ ‖Q.coeff 0‖/2 := by linarith only [hq3n,hs,hs']
      have hbetter := exterior_quartic_small_cubic Q hdeg hE hsmall
      by_cases ht : ‖u‖ ≤ 1/3
      · have he0 : Q.coeff 0 = P.coeff 2+u*P.coeff 3+u*(u*Q.coeff 2) := by
          have ha := hc.2 0
          have hb' := hc.2 1
          linear_combination -ha-u*hb'
        have htri := norm_add_le (P.coeff 2+u*P.coeff 3) (u*(u*Q.coeff 2))
        have htri' := norm_add_le (P.coeff 2) (u*P.coeff 3)
        rw [← he0,norm_mul,norm_mul] at htri
        rw [norm_mul] at htri'
        have hsq := mul_le_mul_of_nonneg_left hbetter (mul_nonneg hU hU)
        have hbase : ‖Q.coeff 0‖ ≤ ‖P.coeff 2‖+‖u‖*‖P.coeff 3‖+4*‖u‖*‖P.coeff 1‖ := by
          nlinarith only [htri,htri',hsq,congrArg (fun x : ℝ => ‖u‖*x) hA]
        have hthird' := mul_le_mul_of_nonneg_left hthird hU
        have hta := mul_le_mul_of_nonneg_right ht h1
        have htb := mul_le_mul_of_nonneg_right ht h2
        nlinarith only [hbase,hthird',hta,htb,hbetter,htail',h1,h2]
      · have hh := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge ht)) hQ0
        have hh' := mul_le_mul_of_nonneg_right hu.le h1
        nlinarith only [hh,hh',hA,hbetter,htail',h1,h2]

/-- The missing-fifth condition alone now suffices for all Goodman rows
    of an at-most-bivalent sextic. -/
theorem bivalent_sextic_missing_fifth_goodman (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (h5 : P.coeff 5 = 0) (hv : AtMostValent 2 P.eval)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases h : n = 3
  · subst n
    exact bivalent_sextic_missing_fifth_goodman_third P hd h0 h5 hv
  · by_cases h' : n = 4
    · subst n
      exact bivalent_sextic_missing_fifth_fourth P hd h0 h5 hv
    · exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
