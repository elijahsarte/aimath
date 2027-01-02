module

public import Goodman.Global.TwoExteriorRoots

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Second divided difference of the reverse Horner polynomial. -/
def hornerSecondDifference (b : ℕ → ℂ) : ℕ → ℂ → ℂ → ℂ → ℂ
  | 0, _, _, _ => 0
  | n+1, x, y, z => x * hornerSecondDifference b n x y z + hornerDifference b n y z

def hornerSecondMoment (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => hornerSecondMoment u n + hornerMoment u n

theorem horner_second_difference_identity (b : ℕ → ℂ) (n : ℕ) (x y z : ℂ) :
    hornerDifference b n x y - hornerDifference b n x z =
      (y-z)*hornerSecondDifference b n x y z := by
  induction n with
  | zero => simp [hornerDifference, hornerSecondDifference]
  | succ n ih =>
    simp only [hornerDifference, hornerSecondDifference]
    linear_combination x * ih + horner_difference_identity b n y z

private theorem unit_mul_norm_le (x a : ℂ) (L : ℝ) (hx : ‖x‖ ≤ 1) (ha : ‖a‖ ≤ L) :
    ‖x*a‖ ≤ L := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg a)).trans (by simpa only [one_mul] using ha)

theorem horner_second_difference_norm_le (b : ℕ → ℂ) (u : ℕ → ℝ) (p : ℕ) (x y z : ℂ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hu : ∀ j ≤ p, ‖b j‖ ≤ u j) :
    ‖hornerSecondDifference b (p+1) x y z‖ ≤ hornerSecondMoment u p := by
  induction p with
  | zero => simp [hornerSecondDifference, hornerDifference, hornerSecondMoment]
  | succ p ih =>
    have hprev := ih (fun j hj => hu j (by omega))
    have hd := horner_difference_norm_le b u p y z hy hz (fun j hj => hu j (by omega))
    change ‖x*hornerSecondDifference b (p+1) x y z + hornerDifference b (p+1) y z‖ ≤
      hornerSecondMoment u p+hornerMoment u p
    exact (norm_add_le _ _).trans (add_le_add (unit_mul_norm_le _ _ _ hx hprev) hd)

/-- Three simultaneous reciprocal roots. The cancellation is done before
    bounding the individual terms. -/
theorem three_horner_roots_bound (b : ℕ → ℂ) (u : ℕ → ℝ) (p : ℕ) (x y z : ℂ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h1 : reverseHorner b (p+3) x = 0) (h2 : reverseHorner b (p+3) y = 0)
    (h3 : reverseHorner b (p+3) z = 0) (hu : ∀ j ≤ p, ‖b j‖ ≤ u j) :
    ‖b (p+1)‖ ≤ hornerSecondMoment u p + 2*hornerMoment u p + hornerMass u p ∧
    ‖b (p+2)‖ ≤ 2*hornerSecondMoment u p + 3*hornerMoment u p ∧
    ‖b (p+3)‖ ≤ hornerSecondMoment u p + hornerMoment u p := by
  have hj : ∀ a c : ℂ, a ≠ c → reverseHorner b (p+3) a = 0 →
      reverseHorner b (p+3) c = 0 → hornerDifference b (p+3) a c = 0 := by
    intro a c hne ha hc
    have h := horner_difference_identity b (p+3) a c
    rw [ha, hc, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hne)
  have hk := horner_second_difference_identity b (p+3) x y z
  rw [hj x y hxy h1 h2, hj x z hxz h1 h3, sub_self] at hk
  have hzero : hornerSecondDifference b (p+3) x y z = 0 :=
    (mul_eq_zero.mp hk.symm).resolve_left (sub_ne_zero.mpr hyz)
  let K := hornerSecondDifference b (p+1) x y z
  let J := hornerDifference b (p+1) y z
  let H := reverseHorner b p z
  change x*(x*K+J)+(y*J+(z*H+b (p+1))) = 0 at hzero
  have hJ := hj y z hyz h2 h3
  change y*(y*J+(z*H+b (p+1)))+(z*(z*H+b (p+1))+b (p+2)) = 0 at hJ
  change z*(z*(z*H+b (p+1))+b (p+2))+b (p+3) = 0 at h3
  have e1 : b (p+1) = -(x*(x*K)+x*J+y*J+z*H) := by linear_combination hzero
  have e2 : b (p+2) = x*(x*(y*K))+x*(x*(z*K))+x*(y*J)+x*(z*J)+y*(z*J) := by
    linear_combination hJ - (y+z)*hzero
  have e3 : b (p+3) = -(x*(y*(z*(x*K)))+x*(y*(z*J))) := by
    linear_combination h3 - z*hJ + y*z*hzero
  have k := horner_second_difference_norm_le b u p x y z hx hy hz hu
  have j := horner_difference_norm_le b u p y z hy hz hu
  have h := reverseHorner_norm_le b u p z hz hu
  change ‖K‖ ≤ hornerSecondMoment u p at k
  change ‖J‖ ≤ hornerMoment u p at j
  change ‖H‖ ≤ hornerMass u p at h
  have xk := unit_mul_norm_le x K _ hx k
  have xxk := unit_mul_norm_le x (x*K) _ hx xk
  have xj := unit_mul_norm_le x J _ hx j
  have yj := unit_mul_norm_le y J _ hy j
  have zj := unit_mul_norm_le z J _ hz j
  have zh := unit_mul_norm_le z H _ hz h
  have a := unit_mul_norm_le x (x*(y*K)) _ hx (unit_mul_norm_le x (y*K) _ hx (unit_mul_norm_le y K _ hy k))
  have c := unit_mul_norm_le x (x*(z*K)) _ hx (unit_mul_norm_le x (z*K) _ hx (unit_mul_norm_le z K _ hz k))
  have d := unit_mul_norm_le x (y*J) _ hx yj
  have e := unit_mul_norm_le x (z*J) _ hx zj
  have f := unit_mul_norm_le y (z*J) _ hy zj
  have g := unit_mul_norm_le x (y*(z*(x*K))) _ hx (unit_mul_norm_le y (z*(x*K)) _ hy (unit_mul_norm_le z (x*K) _ hz xk))
  have l := unit_mul_norm_le x (y*(z*J)) _ hx f
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, norm_neg]
    calc
      _ ≤ ‖x*(x*K)‖+‖x*J‖+‖y*J‖+‖z*H‖ := by
        have h1 := norm_add_le (x*(x*K)) (x*J)
        have h2 := norm_add_le (x*(x*K)+x*J) (y*J)
        have h3 := norm_add_le (x*(x*K)+x*J+y*J) (z*H)
        linarith only [h1, h2, h3]
      _ ≤ _ := by linarith only [xxk,xj,yj,zh]
  · rw [e2]
    calc
      _ ≤ ‖x*(x*(y*K))‖+‖x*(x*(z*K))‖+‖x*(y*J)‖+‖x*(z*J)‖+‖y*(z*J)‖ := by
        have h1 := norm_add_le (x*(x*(y*K))) (x*(x*(z*K)))
        have h2 := norm_add_le (x*(x*(y*K))+x*(x*(z*K))) (x*(y*J))
        have h3 := norm_add_le (x*(x*(y*K))+x*(x*(z*K))+x*(y*J)) (x*(z*J))
        have h4 := norm_add_le (x*(x*(y*K))+x*(x*(z*K))+x*(y*J)+x*(z*J)) (y*(z*J))
        linarith only [h1, h2, h3, h4]
      _ ≤ _ := by linarith only [a,c,d,e,f]
  · rw [e3, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add g l)

theorem horner_second_moment_continuous (u : ℕ → ℝ → ℝ) (hu : ∀ j, Continuous (u j)) (n : ℕ) :
    Continuous (fun x => hornerSecondMoment (fun j => u j x) n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add (horner_majorants_continuous u hu n).2

/-- Degree p+3 bound from three distinct exterior roots of small regular fibers. -/
theorem polynomial_three_exterior_bound (P : Polynomial ℂ) (p : ℕ)
    (hdeg : P.natDegree = p+3) (hv : AtMostValent p P.eval) :
    ‖P.coeff (p+1)‖ ≤ hornerSecondMoment (fun j => ‖P.coeff j‖) p + 2*hornerMoment (fun j => ‖P.coeff j‖) p + hornerMass (fun j => ‖P.coeff j‖) p ∧
    ‖P.coeff (p+2)‖ ≤ 2*hornerSecondMoment (fun j => ‖P.coeff j‖) p + 3*hornerMoment (fun j => ‖P.coeff j‖) p ∧
    ‖P.coeff (p+3)‖ ≤ hornerSecondMoment (fun j => ‖P.coeff j‖) p + hornerMoment (fun j => ‖P.coeff j‖) p := by
  classical
  let u : ℝ → ℕ → ℝ := fun ε j => ‖P.coeff j‖ + ε
  let T : Set ℝ := {ε | ‖P.coeff (p+1)‖ ≤ hornerSecondMoment (u ε) p + 2*hornerMoment (u ε) p + hornerMass (u ε) p ∧
    ‖P.coeff (p+2)‖ ≤ 2*hornerSecondMoment (u ε) p + 3*hornerMoment (u ε) p ∧
    ‖P.coeff (p+3)‖ ≤ hornerSecondMoment (u ε) p + hornerMoment (u ε) p}
  have hc := horner_majorants_continuous (fun j ε => ‖P.coeff j‖+ε)
    (fun _ => continuous_const.add continuous_id) p
  have hs := horner_second_moment_continuous (fun j ε => ‖P.coeff j‖+ε)
    (fun _ => continuous_const.add continuous_id) p
  have hclosed : IsClosed T := (isClosed_le continuous_const ((hs.add (continuous_const.mul hc.2)).add hc.1)).inter
    ((isClosed_le continuous_const ((continuous_const.mul hs).add (continuous_const.mul hc.2))).inter
      (isClosed_le continuous_const (hs.add hc.2)))
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ T := by
    intro ε hε
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    obtain ⟨w, r, hw, hi, hr⟩ := polynomial_regular_fibers P hder ε hε.1
    obtain ⟨E, hE, hroot⟩ := exterior_fiber_card_ge hv w r hi hr
    have hEpos : 0 < E.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hEpos
    have hcard : (E.erase a).card = E.card-1 := Finset.card_erase_of_mem ha
    have hE2 : 1 < (E.erase a).card := by omega
    obtain ⟨c, hc', d, hd', hcd⟩ := Finset.one_lt_card.mp hE2
    obtain ⟨hca, hc'⟩ := Finset.mem_erase.mp hc'
    obtain ⟨hda, hd'⟩ := Finset.mem_erase.mp hd'
    have hac : a ≠ c := Ne.symm hca
    have had : a ≠ d := Ne.symm hda
    have ha1 := (hroot a ha).1
    have hc1 := (hroot c hc').1
    have hd1 := (hroot d hd').1
    have ha0 : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ha1)
    have hc0 : c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hc1)
    have hd0 : d ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hd1)
    let Q := P-C w
    have hQdeg : Q.natDegree = p+3 := by rw [show Q = P-C w from rfl, natDegree_sub_C, hdeg]
    have hrev : ∀ z : ℂ, z ≠ 0 → Q.eval z = 0 → reverseHorner Q.coeff (p+3) z⁻¹ = 0 := by
      intro z hz he
      have hh := reverseHorner_reciprocal Q.coeff (p+3) z hz
      rw [← Polynomial.eval_eq_sum_range' (p := Q) (show Q.natDegree < p+3+1 by omega) z, he] at hh
      exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ hz)
    have hQa : Q.eval a = 0 := by simp only [Q, eval_sub, eval_C, (hroot a ha).2, sub_self]
    have hQc : Q.eval c = 0 := by simp only [Q, eval_sub, eval_C, (hroot c hc').2, sub_self]
    have hQd : Q.eval d = 0 := by simp only [Q, eval_sub, eval_C, (hroot d hd').2, sub_self]
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha1
    have hic : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hc1
    have hid : ‖d⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hd1
    have hne : ∀ a c : ℂ, a ≠ c → a⁻¹ ≠ c⁻¹ := by
      intro a c hac h
      apply hac
      simpa only [inv_inv] using congrArg (fun z : ℂ => z⁻¹) h
    have hlow : ∀ j ≤ p, ‖Q.coeff j‖ ≤ u ε j := by
      intro j _
      change ‖(P-C w).coeff j‖ ≤ ‖P.coeff j‖+ε
      rw [coeff_sub]
      by_cases hj : j = 0
      · subst j
        rw [coeff_C_zero]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hw.le)
      · rw [coeff_C_of_ne_zero hj, sub_zero]
        linarith only [hε.1]
    have hh := three_horner_roots_bound Q.coeff (u ε) p a⁻¹ c⁻¹ d⁻¹ (hne a c hac) (hne a d had) (hne c d hcd) hia hic hid
      (hrev a ha0 hQa) (hrev c hc0 hQc) (hrev d hd0 hQd) hlow
    have hq1 : Q.coeff (p+1) = P.coeff (p+1) := by
      change (P-C w).coeff (p+1) = _
      rw [coeff_sub, coeff_C_of_ne_zero (by omega : p+1 ≠ 0), sub_zero]
    have hq2 : Q.coeff (p+2) = P.coeff (p+2) := by
      change (P-C w).coeff (p+2) = _
      rw [coeff_sub, coeff_C_of_ne_zero (by omega : p+2 ≠ 0), sub_zero]
    have hq3 : Q.coeff (p+3) = P.coeff (p+3) := by
      change (P-C w).coeff (p+3) = _
      rw [coeff_sub, coeff_C_of_ne_zero (by omega : p+3 ≠ 0), sub_zero]
    rw [hq1, hq2, hq3] at hh
    exact hh
  have hz : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have hmem := closure_minimal hsub hclosed hz
  change ‖P.coeff (p+1)‖ ≤ hornerSecondMoment (u 0) p + 2*hornerMoment (u 0) p + hornerMass (u 0) p ∧
    ‖P.coeff (p+2)‖ ≤ 2*hornerSecondMoment (u 0) p + 3*hornerMoment (u 0) p ∧
    ‖P.coeff (p+3)‖ ≤ hornerSecondMoment (u 0) p + hornerMoment (u 0) p at hmem
  simpa only [u, add_zero] using hmem

/-- Explicit coefficientwise estimates for bivalent quintics; the third
    coefficient estimate does not yet imply the Goodman inequality. -/
theorem bivalent_quintic_three_exterior (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) :
    ‖P.coeff 3‖ ≤ 6*‖P.coeff 1‖+3*‖P.coeff 2‖ ∧
    ‖P.coeff 4‖ ≤ 8*‖P.coeff 1‖+3*‖P.coeff 2‖ ∧
    ‖P.coeff 5‖ ≤ 3*‖P.coeff 1‖+‖P.coeff 2‖ := by
  obtain ⟨h3,h4,h5⟩ := polynomial_three_exterior_bound P 2 hd hv
  simp only [hornerSecondMoment, hornerMoment, hornerMass, h0, norm_zero, zero_add] at h3 h4 h5
  exact ⟨by linarith only [h3], by linarith only [h4], by linarith only [h5]⟩

/-- The fourth and subsequent Goodman inequalities for bivalent quintics. -/
theorem bivalent_quintic_goodman_from_four (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) :
    ∀ n, 4 ≤ n → ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  intro n hn
  obtain ⟨_, h4, h5⟩ := bivalent_quintic_three_exterior P hd h0 hv
  by_cases h : n ≤ 5
  · have hn45 : n = 4 ∨ n = 5 := by omega
    rcases hn45 with rfl | rfl
    · have he : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
        norm_num [bound, D, Finset.sum_range_succ, Nat.factorial]
      rw [he]
      linarith only [h4, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2)]
    · have he : bound 2 5 P.coeff = 35*‖P.coeff 1‖+20*‖P.coeff 2‖ := by
        norm_num [bound, D, Finset.sum_range_succ, Nat.factorial]
      rw [he]
      linarith only [h5, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2)]
  · have hz : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz, norm_zero]
    unfold bound
    exact Finset.sum_nonneg (fun j hj => mul_nonneg
      (d_nonneg 2 (j+1) n (by have hlt := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

end Goodman
end
end
