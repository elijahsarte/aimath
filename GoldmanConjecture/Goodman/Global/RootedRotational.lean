module

public import Goodman.Global.ResidueCoefficients
public import Goodman.Global.ExteriorFibers
public import Goodman.Global.SaturatedFiber
public import Goodman.Global.ThreeExteriorRoots

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A nonzero power fiber on which the function vanishes contributes m
    points, in addition to the origin. Thus equality p=m is excluded too. -/
theorem rooted_rotational_nonzero {p m k : ℕ} (hm : 0 < m) (hpm : p ≤ m)
    (hk : 0 < k) (B : ℂ → ℂ) (hv : AtMostValent p (fun z => z^k * B (z^m)))
    {u : ℂ} (hu : u ≠ 0) (hu1 : ‖u‖ < 1) : B u ≠ 0 := by
  classical
  intro hb
  obtain ⟨a, hi, he⟩ := power_fiber_disk m hm hu hu1
  let S := Finset.univ.image a
  have hs : S.card = m := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hi]
    simp
  have hnot : (0 : ℂ) ∉ S := by
    intro h
    obtain ⟨i, _, hi0⟩ := Finset.mem_image.mp h
    have hp := (he i).2
    rw [hi0, zero_pow (Nat.ne_of_gt hm)] at hp
    exact hu hp.symm
  have hbound := interior_fiber_card_le hv 0 (insert 0 S) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · refine ⟨?_, ?_⟩
      · change ‖(0 : ℂ)‖ < 1
        simp
      · simp [zero_pow (Nat.ne_of_gt hk)]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(he i).1, by simp [(he i).2, hb]⟩)
  rw [Finset.card_insert_of_notMem hnot, hs] at hbound
  omega

/-- Rooted rotational polynomials have the exterior-root binomial bound
    even when the rotational order equals the allowed valence. -/
theorem rooted_rotational_coeff {p m k : ℕ} (hm : 0 < m) (hpm : p ≤ m)
    (hk : 0 < k) (B : Polynomial ℂ) (h0 : B.eval 0 ≠ 0)
    (hv : AtMostValent p (fun z => z^k * B.eval (z^m))) (j : ℕ) :
    ‖B.coeff j‖ ≤ (B.natDegree.choose j : ℝ)*‖B.coeff 0‖ := by
  apply exterior_polynomial_coeff B _ j
  intro a ha
  have hz : B.eval a = 0 := Polynomial.isRoot_of_mem_roots ha
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at hz
    exact h0 hz
  apply le_of_not_gt
  intro ha1
  exact rooted_rotational_nonzero hm hpm hk B.eval hv ha0 ha1 hz

/-- Odd quintics in coefficient form: the rooted rotational constraint
    improves the third coefficient bound and closes this special case. -/
theorem bivalent_odd_quintic_third (a b c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hv : AtMostValent 2 (fun z => a*z+b*z^3+c*z^5)) : ‖b‖ ≤ 2*‖a‖ := by
  let B : Polynomial ℂ := monomial 0 a+monomial 1 b+monomial 2 c
  have h0 : B.coeff 0 = a := by norm_num [B, coeff_add, coeff_monomial, Finsupp.single_apply]
  have h1 : B.coeff 1 = b := by norm_num [B, coeff_add, coeff_monomial, Finsupp.single_apply]
  have h2 : B.coeff 2 = c := by norm_num [B, coeff_add, coeff_monomial, Finsupp.single_apply]
  have hd : B.natDegree = 2 := by
    have hne : B.coeff 2 ≠ 0 := by rw [h2]; exact hc
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ hne
    dsimp only [B]
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · exact (Polynomial.natDegree_monomial_le a).trans (by decide)
      · exact (Polynomial.natDegree_monomial_le b).trans (by decide)
    · exact Polynomial.natDegree_monomial_le c
  have hB0 : B.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero, h0]; exact ha
  have he : (fun z : ℂ => z^1 * B.eval (z^2)) = (fun z : ℂ => a*z+b*z^3+c*z^5) := by
    funext z
    simp only [B, eval_add, eval_monomial]
    ring
  have hBv : AtMostValent 2 (fun z => z^1 * B.eval (z^2)) := by rw [he]; exact hv
  have h := rooted_rotational_coeff (p := 2) (m := 2) (k := 1) (by decide) (by decide)
    (by decide) B hB0 hBv 1
  rw [hd, h1, h0] at h
  norm_num [Nat.choose] at h ⊢
  exact h

/-- All Goodman inequalities for an odd bivalent quintic, without an
    extra nonzero-linear-coefficient hypothesis. -/
theorem bivalent_odd_quintic_goodman (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) (h2 : P.coeff 2 = 0) (h4 : P.coeff 4 = 0)
    (hv : AtMostValent 2 P.eval) (n : ℕ) (hn : 2 < n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases h : n = 3
  · subst n
    have hP : P ≠ 0 := by
      intro he
      simp [he] at hd
    have h5 : P.coeff 5 ≠ 0 := by
      have hh : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      change P.coeff P.natDegree ≠ 0 at hh
      rwa [hd] at hh
    have h1 : P.coeff 1 ≠ 0 := by
      intro he
      have hlow : ∀ j < 2, P.coeff j = 0 := by
        intro j hj
        have hj' : j = 0 ∨ j = 1 := by omega
        rcases hj' with rfl | rfl
        · exact h0
        · exact he
      have hbound := saturated_origin_coeff_bound P 2 hv hlow 3
      rw [h2, norm_zero, mul_zero] at hbound
      have hz : ‖P.coeff 5‖ = 0 := le_antisymm hbound (norm_nonneg _)
      exact h5 (norm_eq_zero.mp hz)
    have he : P.eval = (fun z => P.coeff 1*z+P.coeff 3*z^3+P.coeff 5*z^5) := by
      funext z
      rw [Polynomial.eval_eq_sum_range, hd]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h2, h4, zero_mul, zero_add, add_zero, pow_one]
    have hv' : AtMostValent 2 (fun z => P.coeff 1*z+P.coeff 3*z^3+P.coeff 5*z^5) := by
      rw [← he]
      exact hv
    have hb := bivalent_odd_quintic_third (P.coeff 1) (P.coeff 3) (P.coeff 5) h1 h5 hv'
    have hD : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
      norm_num [bound, D, Finset.sum_range_succ, Nat.factorial]
    rw [hD, h2, norm_zero]
    linarith only [hb, norm_nonneg (P.coeff 1)]
  · exact bivalent_quintic_goodman_from_four P hd h0 hv n (by omega)

end Goodman
end
end
