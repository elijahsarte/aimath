module

public import Goodman.Global.ExteriorFibers

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Horner evaluation with coefficients in increasing original order. -/
def reverseHorner (b : ℕ → ℂ) : ℕ → ℂ → ℂ
  | 0, _ => b 0
  | n+1, x => x * reverseHorner b n x + b (n+1)

/-- Divided difference without division, defined even at coincident nodes. -/
def hornerDifference (b : ℕ → ℂ) : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 0
  | n+1, x, y => x * hornerDifference b n x y + reverseHorner b n y

def hornerMass (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | n+1 => hornerMass u n + u (n+1)

def hornerMoment (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | n+1 => hornerMoment u n + hornerMass u (n+1)

/-- The divided difference telescopes exactly, before applying norms. -/
theorem horner_difference_identity (b : ℕ → ℂ) (n : ℕ) (x y : ℂ) :
    reverseHorner b n x - reverseHorner b n y = (x-y)*hornerDifference b n x y := by
  induction n with
  | zero => simp [reverseHorner, hornerDifference]
  | succ n ih =>
    simp only [reverseHorner, hornerDifference]
    linear_combination x * ih

/-- A Horner polynomial is controlled by the absolute coefficient sum. -/
theorem reverseHorner_norm_le (b : ℕ → ℂ) (u : ℕ → ℝ) (n : ℕ) (x : ℂ)
    (hx : ‖x‖ ≤ 1) (hu : ∀ j ≤ n, ‖b j‖ ≤ u j) :
    ‖reverseHorner b n x‖ ≤ hornerMass u n := by
  induction n with
  | zero => exact hu 0 le_rfl
  | succ n ih =>
    have hprev := ih (fun j hj => hu j (by omega))
    have hmul : ‖x * reverseHorner b n x‖ ≤ ‖reverseHorner b n x‖ := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    change ‖x*reverseHorner b n x+b (n+1)‖ ≤ hornerMass u n+u (n+1)
    exact (norm_add_le _ _).trans (add_le_add (hmul.trans hprev) (hu _ le_rfl))

/-- The difference of the reversed Horner polynomial has a triangular
    coefficient majorant, rather than an iterated unsigned product bound. -/
theorem horner_difference_norm_le (b : ℕ → ℂ) (u : ℕ → ℝ) (n : ℕ) (x y : ℂ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hu : ∀ j ≤ n, ‖b j‖ ≤ u j) :
    ‖hornerDifference b (n+1) x y‖ ≤ hornerMoment u n := by
  induction n with
  | zero => simpa [hornerDifference, reverseHorner, hornerMoment] using hu 0 le_rfl
  | succ n ih =>
    have hprev := ih (fun j hj => hu j (by omega))
    have hm : ‖x*hornerDifference b (n+1) x y‖ ≤ ‖hornerDifference b (n+1) x y‖ := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    change ‖x*hornerDifference b (n+1) x y+reverseHorner b (n+1) y‖ ≤
      hornerMoment u n+hornerMass u (n+1)
    exact (norm_add_le _ _).trans (add_le_add (hm.trans hprev)
      (reverseHorner_norm_le b u (n+1) y hy hu))

/-- Two zeros of the reversed polynomial inside the CLOSED disk give
    sharper bounds on its last two coefficients by exact elimination. -/
theorem two_horner_roots_bound (b : ℕ → ℂ) (u : ℕ → ℝ) (p : ℕ) (x y : ℂ)
    (hxy : x ≠ y) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h1 : reverseHorner b (p+2) x = 0) (h2 : reverseHorner b (p+2) y = 0)
    (hu : ∀ j ≤ p, ‖b j‖ ≤ u j) :
    ‖b (p+1)‖ ≤ hornerMoment u p + hornerMass u p ∧
      ‖b (p+2)‖ ≤ hornerMoment u p := by
  have hzero : hornerDifference b (p+2) x y = 0 := by
    have hh := horner_difference_identity b (p+2) x y
    rw [h1, h2, sub_self] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hxy)
  change x * hornerDifference b (p+1) x y + reverseHorner b (p+1) y = 0 at hzero
  have hnext : b (p+1) = -(x*hornerDifference b (p+1) x y + y*reverseHorner b p y) := by
    change x * hornerDifference b (p+1) x y + (y*reverseHorner b p y+b (p+1)) = 0 at hzero
    linear_combination hzero
  have hlast : b (p+2) = y*(x*hornerDifference b (p+1) x y) := by
    change y*reverseHorner b (p+1) y+b (p+2) = 0 at h2
    have hh : reverseHorner b (p+1) y = -(x*hornerDifference b (p+1) x y) := by
      linear_combination hzero
    rw [hh] at h2
    linear_combination h2
  have hd := horner_difference_norm_le b u p x y hx hy hu
  have hm := reverseHorner_norm_le b u p y hy hu
  have hxd : ‖x*hornerDifference b (p+1) x y‖ ≤ hornerMoment u p := by
    rw [norm_mul]
    calc
      _ ≤ 1*‖hornerDifference b (p+1) x y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hd
  have hym : ‖y*reverseHorner b p y‖ ≤ hornerMass u p := by
    rw [norm_mul]
    calc
      _ ≤ 1*‖reverseHorner b p y‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hm
  constructor
  · rw [hnext, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add hxd hym)
  · rw [hlast, norm_mul]
    calc
      _ ≤ 1*‖x*hornerDifference b (p+1) x y‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hxd

/-- Reverse Horner evaluation at a reciprocal equals the ordinary power sum
    after multiplication by the corresponding power of the exterior root. -/
theorem reverseHorner_reciprocal (b : ℕ → ℂ) (n : ℕ) (a : ℂ) (ha : a ≠ 0) :
    reverseHorner b n a⁻¹ * a^n = ∑ j ∈ Finset.range (n+1), b j*a^j := by
  induction n with
  | zero => simp [reverseHorner]
  | succ n ih =>
    calc
      _ = (a⁻¹*reverseHorner b n a⁻¹+b (n+1))*(a^n*a) := by rw [reverseHorner, pow_succ]
      _ = (reverseHorner b n a⁻¹*a^n)*(a⁻¹*a)+b (n+1)*(a^n*a) := by ring
      _ = (∑ j ∈ Finset.range (n+1), b j*a^j)+b (n+1)*a^(n+1) := by
        rw [inv_mul_cancel₀ ha, mul_one, ih, pow_succ]
      _ = _ := (Finset.sum_range_succ _ _).symm

/-- Both majorants vary continuously with an additive perturbation. -/
theorem horner_majorants_continuous (u : ℕ → ℝ → ℝ) (hu : ∀ j, Continuous (u j)) (n : ℕ) :
    Continuous (fun x => hornerMass (fun j => u j x) n) ∧
    Continuous (fun x => hornerMoment (fun j => u j x) n) := by
  induction n with
  | zero => exact ⟨hu 0, hu 0⟩
  | succ n ih =>
    have hm : Continuous (fun x => hornerMass (fun j => u j x) (n+1)) := ih.1.add (hu (n+1))
    exact ⟨hm, ih.2.add hm⟩

/-- Degree p+2: the two exterior roots in an arbitrarily small regular fiber
    are used jointly. No assumption about the other p roots is needed. -/
theorem polynomial_two_exterior_bound (P : Polynomial ℂ) (p : ℕ)
    (hdeg : P.natDegree = p+2) (hv : AtMostValent p P.eval) :
    ‖P.coeff (p+1)‖ ≤ hornerMoment (fun j => ‖P.coeff j‖) p + hornerMass (fun j => ‖P.coeff j‖) p ∧
    ‖P.coeff (p+2)‖ ≤ hornerMoment (fun j => ‖P.coeff j‖) p := by
  classical
  let u : ℝ → ℕ → ℝ := fun ε j => ‖P.coeff j‖ + ε
  let T : Set ℝ := {ε | ‖P.coeff (p+1)‖ ≤ hornerMoment (u ε) p + hornerMass (u ε) p ∧
    ‖P.coeff (p+2)‖ ≤ hornerMoment (u ε) p}
  have hc := horner_majorants_continuous (fun j ε => ‖P.coeff j‖+ε)
    (fun _ => continuous_const.add continuous_id) p
  have hclosed : IsClosed T := (isClosed_le continuous_const (hc.2.add hc.1)).inter
    (isClosed_le continuous_const hc.2)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ T := by
    intro ε hε
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    obtain ⟨w, r, hw, hi, hr⟩ := polynomial_regular_fibers P hder ε hε.1
    obtain ⟨E, hE, hroot⟩ := exterior_fiber_card_ge hv w r hi hr
    have hE2 : 1 < E.card := by omega
    obtain ⟨a, ha, c, hc', hac⟩ := Finset.one_lt_card.mp hE2
    have ha1 := (hroot a ha).1
    have hc1 := (hroot c hc').1
    have ha0 : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ha1)
    have hc0 : c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hc1)
    let Q := P-C w
    have hQdeg : Q.natDegree = p+2 := by rw [show Q = P-C w from rfl, natDegree_sub_C, hdeg]
    have hrev : ∀ z : ℂ, z ≠ 0 → Q.eval z = 0 → reverseHorner Q.coeff (p+2) z⁻¹ = 0 := by
      intro z hz he
      have hh := reverseHorner_reciprocal Q.coeff (p+2) z hz
      rw [← Polynomial.eval_eq_sum_range' (p := Q) (show Q.natDegree < p+2+1 by omega) z, he] at hh
      exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ hz)
    have hQa : Q.eval a = 0 := by simp only [Q, eval_sub, eval_C, (hroot a ha).2, sub_self]
    have hQc : Q.eval c = 0 := by simp only [Q, eval_sub, eval_C, (hroot c hc').2, sub_self]
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha1
    have hic : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hc1
    have hne : a⁻¹ ≠ c⁻¹ := by
      intro h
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
    have hh := two_horner_roots_bound Q.coeff (u ε) p a⁻¹ c⁻¹ hne hia hic
      (hrev a ha0 hQa) (hrev c hc0 hQc) hlow
    have hq1 : Q.coeff (p+1) = P.coeff (p+1) := by
      change (P-C w).coeff (p+1) = _
      rw [coeff_sub, coeff_C_of_ne_zero (by omega : p+1 ≠ 0), sub_zero]
    have hq2 : Q.coeff (p+2) = P.coeff (p+2) := by
      change (P-C w).coeff (p+2) = _
      rw [coeff_sub, coeff_C_of_ne_zero (by omega : p+2 ≠ 0), sub_zero]
    rw [hq1, hq2] at hh
    exact hh
  have hz : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have hmem := closure_minimal hsub hclosed hz
  change ‖P.coeff (p+1)‖ ≤ hornerMoment (u 0) p + hornerMass (u 0) p ∧
    ‖P.coeff (p+2)‖ ≤ hornerMoment (u 0) p at hmem
  simpa only [u, add_zero] using hmem

/-- In particular, the bounds for arbitrary bivalent quartics improve the
    first omitted coefficient envelope from 5|a1|+2|a2| to 3|a1|+2|a2|. -/
theorem bivalent_quartic_two_exterior (P : Polynomial ℂ) (hd : P.natDegree = 4)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) :
    ‖P.coeff 3‖ ≤ 3*‖P.coeff 1‖+2*‖P.coeff 2‖ ∧
    ‖P.coeff 4‖ ≤ 2*‖P.coeff 1‖+‖P.coeff 2‖ := by
  obtain ⟨h3, h4⟩ := polynomial_two_exterior_bound P 2 hd hv
  simp only [hornerMoment, hornerMass, h0, norm_zero, zero_add] at h3 h4
  exact ⟨by linarith only [h3], by linarith only [h4]⟩


/-- For degree-four bivalent polynomials, both relevant Goodman inequalities
    follow from the stronger simultaneous exterior-root estimates. -/
theorem bivalent_quartic_goodman (P : Polynomial ℂ) (hd : P.natDegree = 4)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) :
    ∀ n, 2 < n → ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  intro n hn
  obtain ⟨h3, h4⟩ := bivalent_quartic_two_exterior P hd h0 hv
  by_cases h : n ≤ 4
  · have hn34 : n = 3 ∨ n = 4 := by omega
    rcases hn34 with rfl | rfl
    · have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
        norm_num [bound, D, Finset.sum_range_succ, Nat.factorial]
      rw [he]
      linarith only [h3, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2)]
    · have he : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
        norm_num [bound, D, Finset.sum_range_succ, Nat.factorial]
      rw [he]
      linarith only [h4, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2)]
  · have hz : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz, norm_zero]
    unfold bound
    exact Finset.sum_nonneg (fun j hj => mul_nonneg
      (d_nonneg 2 (j+1) n (by have hlt := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

end Goodman
end
end
