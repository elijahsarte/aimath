module

public import Goodman.Global.TwoSparseTail

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The exact target-index recurrence, with positive denominators cleared. -/
theorem d_target_step_identity (p k n : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    D p k (n+1)*((n : ℝ)-p)*(((n : ℝ)+1)^2-(k : ℝ)^2) =
      D p k n*((n : ℝ)+p+1)*((n : ℝ)^2-(k : ℝ)^2) := by
  have hkn : (k : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt hkp hn)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpN : (p : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < (n : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hkn) (show 0 < (n : ℝ)+k by linarith only [hkn,hk0])]
  have ha : 0 < ((n : ℝ)+1)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (n : ℝ)+1-k by linarith only [hkn]) (show 0 < (n : ℝ)+1+k by linarith only [hkn,hk0])]
  unfold D
  rw [show n+1+p = (n+p)+1 by omega, Nat.factorial_succ,
    show n+1-p-1 = (n-p-1)+1 by omega, Nat.factorial_succ,
    show n-p-1+1 = n-p by omega]
  push_cast [Nat.cast_sub (Nat.le_of_lt hn)]
  have hf : ((p+k).factorial : ℝ) ≠ 0 := by positivity
  have hg : ((p-k).factorial : ℝ) ≠ 0 := by positivity
  have hq : ((n-p-1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hf,hg,hq,ha.ne',hb.ne',sub_ne_zero.mpr (Ne.symm hpN.ne)]

/-- A real algebra inequality for the recurrence. Here s is the excess
    target index, x=n-k and y=n+k. -/
theorem quadratic_growth_cross (s x y v : ℝ) (hs : 2 ≤ s) (hx : s ≤ x)
    (hy : s ≤ y) (hv : s+7 ≤ v) :
    s*(x+1)*(x+2)*(y+1) ≤ v*x^2*y := by
  have hs0 : 0 < s := by linarith only [hs]
  have hx0 : 0 < x := by linarith only [hs,hx]
  have hy0 : 0 < y := by linarith only [hs,hy]
  have hsmall : (x+1)*(x+2) ≤ x^2+4*x := by nlinarith only [hs,hx]
  have h1a := mul_le_mul_of_nonneg_left hsmall hs0.le
  have h1b := mul_le_mul_of_nonneg_right hx (show 0 ≤ 4*x by positivity)
  have h1 : s*((x+1)*(x+2)) ≤ (s+4)*x^2 := by nlinarith only [h1a,h1b]
  have h2 : s*(y+1) ≤ (s+1)*y := by nlinarith only [hy]
  have hprod := mul_le_mul h1 h2 (show 0 ≤ s*(y+1) by positivity) (show 0 ≤ (s+4)*x^2 by positivity)
  have h3a : (s+4)*(s+1) ≤ (s+7)*s := by nlinarith only [hs]
  have h3b := mul_le_mul_of_nonneg_right hv hs0.le
  have h3 := mul_le_mul_of_nonneg_right (h3a.trans h3b) (show 0 ≤ x^2*y by positivity)
  by_contra h
  have ht := mul_lt_mul_of_pos_left (lt_of_not_ge h) hs0
  nlinarith only [hprod,h3,ht]

/-- All rows beyond the first dominate a quadratic in the distance from k,
    for arbitrary valence at least three. -/
theorem d_ge_quadratic_distance (p k n : ℕ) (hp : 3 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hn : p+2 ≤ n) :
    ((n : ℝ)-k)*((n : ℝ)+1-k) ≤ D p k n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 := d_first_ge_triangle p k hp hk hkp
    have h2 := d_second_ge_double_first p k (by omega) hk hkp
    push_cast
    nlinarith only [h1,h2]
  | succ n hn ih =>
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hn' : (p : ℝ)+2 ≤ n := by exact_mod_cast hn
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
    let s := (n : ℝ)-p
    let x := (n : ℝ)-k
    let y := (n : ℝ)+k
    let v := (n : ℝ)+p+1
    have hs : 2 ≤ s := by dsimp [s]; linarith only [hn']
    have hx : s ≤ x := by dsimp [s,x]; linarith only [hkp']
    have hy : s ≤ y := by dsimp [s,y]; linarith only [hp',hk']
    have hv : s+7 ≤ v := by dsimp [s,v]; linarith only [hp']
    have hx0 : 0 < x := by linarith only [hs,hx]
    have hy0 : 0 < y := by linarith only [hs,hy]
    have hs0 : 0 < s := by linarith only [hs]
    have hv0 : 0 < v := by linarith only [hv,hs]
    have hcross := quadratic_growth_cross s x y v hs hx hy hv
    have hcross' := mul_le_mul_of_nonneg_right hcross (show 0 ≤ x+1 by positivity)
    have hstep := d_target_step_identity p k n hk hkp (by omega)
    have he1 : (n : ℝ)^2-(k : ℝ)^2 = x*y := by dsimp [x,y]; ring
    have he2 : ((n : ℝ)+1)^2-(k : ℝ)^2 = (x+1)*(y+1) := by dsimp [x,y]; ring
    rw [he1,he2] at hstep
    change D p k (n+1)*s*((x+1)*(y+1)) = D p k n*v*(x*y) at hstep
    have hi : x*(x+1) ≤ D p k n := by
      dsimp only [x]
      have he : (n : ℝ)-k+1 = (n : ℝ)+1-k := by ring
      rw [he]
      exact ih
    have hmul := mul_le_mul_of_nonneg_right hi (show 0 ≤ v*(x*y) by positivity)
    push_cast
    have hgoal : (n : ℝ)+1-k = x+1 := by dsimp [x]; ring
    have hgoal' : (n : ℝ)+1+1-k = x+2 := by dsimp [x]; ring
    rw [hgoal,hgoal']
    by_contra hbad
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hbad) (show 0 < s*((x+1)*(y+1)) by positivity)
    nlinarith only [hcross',hstep,hmul,hlt]

/-- At valence two the explicit odd interpolation weights give the same
    quadratic comparison for n≥4. -/
theorem d_ge_quadratic_distance_ge_two (p k n : ℕ) (hp : 2 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hn : p+2 ≤ n) :
    ((n : ℝ)-k)*((n : ℝ)+1-k) ≤ D p k n := by
  by_cases hp2 : p = 2
  · subst p
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have hn1 : 0 ≤ (n : ℝ)-1 := by linarith only [hn']
    by_cases hk1 : k = 1
    · subst k
      have he : oddBasis 2 1 (n : ℝ) = -((n : ℝ)*((n : ℝ)^2-4)/3) := by
        unfold oddBasis
        rw [show (Finset.range 2).erase (1-1) = {1} by decide,Finset.prod_singleton]
        norm_num ; ring
      have hpos : 0 ≤ (n : ℝ)^2-4 := by
        nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ)-4 by linarith only [hn']) (show 0 ≤ (n : ℝ)+4 by positivity)]
      rw [← abs_oddBasis_eq_D 2 1 n (by decide) (by decide) (by omega),he,abs_neg,
        abs_of_nonneg (div_nonneg (mul_nonneg hn0 hpos) (by norm_num : (0 : ℝ) ≤ 3))]
      have h : 0 ≤ (n : ℝ)^2-3*n-1 := by
        nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ)-4 by linarith only [hn']) (show 0 ≤ (n : ℝ)+1 by positivity)]
      have hh := mul_nonneg h hn0
      norm_num
      nlinarith only [hh]
    · have hk2 : k = 2 := by omega
      subst k
      have he : oddBasis 2 2 (n : ℝ) = (n : ℝ)*((n : ℝ)^2-1)/6 := by
        unfold oddBasis
        rw [show (Finset.range 2).erase (2-1) = {0} by decide,Finset.prod_singleton]
        norm_num ; ring
      have hpos : 0 ≤ (n : ℝ)^2-1 := by
        nlinarith only [mul_nonneg hn1 (show 0 ≤ (n : ℝ)+1 by positivity)]
      rw [← abs_oddBasis_eq_D 2 2 n (by decide) (by decide) (by omega),he,
        abs_of_nonneg (div_nonneg (mul_nonneg hn0 hpos) (by norm_num : (0 : ℝ) ≤ 6))]
      have h : 0 ≤ (n : ℝ)^2-5*n+12 := by
        nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ)-4 by linarith only [hn']) hn1]
      have hh := mul_nonneg h hn1
      norm_num
      nlinarith only [hh]
  · exact d_ge_quadratic_distance p k n (by omega) hk hkp hn

/-- The three exterior-root rows at an effective degree q+3 are dominated
    by the smaller-valence Goodman weights whenever q>p≥2. -/
theorem three_sparse_weight_rows (p q k : ℕ) (hp : 2 ≤ p) (hq : p < q)
    (hk : 0 < k) (hkp : k ≤ p) :
    let r := (q : ℝ)+1-k
    (r+1)*(r+2)/2 ≤ D p k (q+1) ∧
      r*(r+2) ≤ D p k (q+2) ∧ r*(r+1)/2 ≤ D p k (q+3) := by
  let r := (q : ℝ)+1-k
  have hq' : (p : ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q by omega)
  have hk' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hr : 2 ≤ r := by dsimp [r]; linarith only [hq',hk']
  have h1 := d_ge_quadratic_distance_ge_two p k (q+1) hp hk hkp (by omega)
  have h2 := d_ge_quadratic_distance_ge_two p k (q+2) hp hk hkp (by omega)
  have h3 := d_ge_quadratic_distance_ge_two p k (q+3) hp hk hkp (by omega)
  push_cast at h1 h2 h3
  have h1' : r*(r+1) ≤ D p k (q+1) := by dsimp [r]; nlinarith only [h1]
  have h2' : (r+1)*(r+2) ≤ D p k (q+2) := by dsimp [r]; nlinarith only [h2]
  have h3' : (r+2)*(r+3) ≤ D p k (q+3) := by dsimp [r]; nlinarith only [h3]
  change (r+1)*(r+2)/2 ≤ D p k (q+1) ∧ r*(r+2) ≤ D p k (q+2) ∧ r*(r+1)/2 ≤ D p k (q+3)
  constructor
  · nlinarith only [h1',mul_nonneg (show 0 ≤ r-2 by linarith only [hr]) (show 0 ≤ r+1 by linarith only [hr])]
  constructor
  · linarith only [h2',hr]
  · nlinarith only [h3',sq_nonneg r,hr]

/-- Arbitrary-degree three adjacent sparse tails, for p≥2. -/
theorem polynomial_three_sparse_tail_goodman (P : Polynomial ℂ) (p : ℕ)
    (hp : 2 ≤ p) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (hd : p+3 ≤ P.natDegree)
    (hs : ∀ j, p < j → j+2 < P.natDegree → P.coeff j = 0)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hd3 : P.natDegree = p+3
  · exact polynomial_degree_le_p_add_three_goodman P p hp (by omega) h0 hv n hn
  let q := P.natDegree-3
  have hq : p < q := by dsimp [q]; omega
  have hdq : P.natDegree = q+3 := by dsimp [q]; omega
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hrows := polynomial_three_exterior_bound P q hdq (valence_monotone hq.le hv)
  change ‖P.coeff (q+1)‖ ≤ hornerSecondMoment b q+2*hornerMoment b q+hornerMass b q ∧
    ‖P.coeff (q+2)‖ ≤ 2*hornerSecondMoment b q+3*hornerMoment b q ∧
    ‖P.coeff (q+3)‖ ≤ hornerSecondMoment b q+hornerMoment b q at hrows
  obtain ⟨hM,hW⟩ := horner_majorants_sum b q
  have hV := horner_second_moment_sum b q
  have hb0 : b 0 = 0 := by simp [b,h0]
  rw [Finset.sum_range_succ'] at hM hW hV
  simp only [hb0,mul_zero,add_zero] at hM hW hV
  have hzero (j : ℕ) (hj : j ∈ Finset.range q) (hjp : j ∉ Finset.range p) : b (j+1) = 0 := by
    have hjq := Finset.mem_range.mp hj
    have hnp : ¬j < p := fun h => hjp (Finset.mem_range.mpr h)
    dsimp [b]
    rw [hs (j+1) (by omega) (by omega),norm_zero]
  have heM : hornerMass b q = ∑ j ∈ Finset.range p, b (j+1) := by
    rw [hM]
    symm
    exact Finset.sum_subset (Finset.range_mono hq.le) hzero
  have heW : hornerMoment b q = ∑ j ∈ Finset.range p, ((q : ℝ)+1-((j+1 : ℕ) : ℝ))*b (j+1) := by
    rw [hW]
    symm
    apply Finset.sum_subset (Finset.range_mono hq.le)
    intro j hj hjp
    rw [hzero j hj hjp,mul_zero]
  have heV : hornerSecondMoment b q = ∑ j ∈ Finset.range p, (((q : ℝ)-((j+1 : ℕ) : ℝ))*((q : ℝ)+1-((j+1 : ℕ) : ℝ))/2)*b (j+1) := by
    rw [hV]
    symm
    apply Finset.sum_subset (Finset.range_mono hq.le)
    intro j hj hjp
    rw [hzero j hj hjp,mul_zero]
  by_cases h1 : n = q+1
  · subst n
    apply hrows.1.trans
    rw [heV,heW,heM,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have h := Finset.mem_range.mp hj; omega
    have hh := (three_sparse_weight_rows p q (j+1) hp hq (by omega) hjp).1
    have hmul := mul_le_mul_of_nonneg_right hh (norm_nonneg (P.coeff (j+1)))
    dsimp [b]
    nlinarith only [hmul]
  by_cases h2 : n = q+2
  · subst n
    apply hrows.2.1.trans
    rw [heV,heW,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have h := Finset.mem_range.mp hj; omega
    have hh := (three_sparse_weight_rows p q (j+1) hp hq (by omega) hjp).2.1
    have hmul := mul_le_mul_of_nonneg_right hh (norm_nonneg (P.coeff (j+1)))
    dsimp [b]
    nlinarith only [hmul]
  by_cases h3 : n = q+3
  · subst n
    apply hrows.2.2.trans
    rw [heV,heW,← Finset.sum_add_distrib]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have h := Finset.mem_range.mp hj; omega
    have hh := (three_sparse_weight_rows p q (j+1) hp hq (by omega) hjp).2.2
    have hmul := mul_le_mul_of_nonneg_right hh (norm_nonneg (P.coeff (j+1)))
    dsimp [b]
    nlinarith only [hmul]
  have hz : P.coeff n = 0 := by
    by_cases ht : P.natDegree < n
    · exact coeff_eq_zero_of_natDegree_lt ht
    · exact hs n hn (by omega)
  rw [hz,norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n (by have h := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

end Goodman
end
end
