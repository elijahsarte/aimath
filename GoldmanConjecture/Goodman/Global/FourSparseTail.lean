module

public import Goodman.Global.FourNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A cubic comparison for the target-index recurrence. -/
theorem cubic_growth_cross (s x y v : ℝ) (hs : 2 ≤ s) (hx : s ≤ x)
    (hy : s+5 ≤ y) (hv : s+9 ≤ v) :
    s*(x+1)*(x+3)*(y+1) ≤ v*x^2*y := by
  have hs0 : 0 ≤ s := by linarith only [hs]
  have hx0 : 0 ≤ x := by linarith only [hs,hx]
  have hy0 : 0 ≤ y := by linarith only [hs,hy]
  have hsmall : (x+1)*(x+3) ≤ x^2+6*x := by nlinarith only [hs,hx]
  have h1a := mul_le_mul_of_nonneg_left hsmall hs0
  have h1b := mul_le_mul_of_nonneg_right hx (show 0 ≤ 6*x by positivity)
  have h1 : s*((x+1)*(x+3)) ≤ (s+6)*x^2 := by nlinarith only [h1a,h1b]
  have h2a : (s+6)*(y+1) ≤ (s+9)*y := by nlinarith only [hs,hy]
  have h2b := mul_le_mul_of_nonneg_right hv hy0
  have h2 := h2a.trans h2b
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ y+1 by positivity)
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  nlinarith only [h3,h4]

/-- For p≥4 all rows after the first dominate a cubic rising product. -/
theorem d_ge_cubic_distance (p k n : ℕ) (hp : 4 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hn : p+2 ≤ n) :
    ((n : ℝ)-k)*((n : ℝ)+1-k)*((n : ℝ)+2-k)/2 ≤ D p k n := by
  induction n, hn using Nat.le_induction with
  | base =>
    let r := (p : ℝ)+1-k
    have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
    have hr : 1 ≤ r := by dsimp [r]; linarith only [hkp']
    have hcast : ((p+1-k : ℕ) : ℝ) = r := by
      dsimp only [r]
      rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
    have h1 := d_first_ge_four_pair_weight p k (p+1-k) hp hk hkp (by omega)
    rw [hcast] at h1
    have h2 := d_second_ge_triple_first p k hp hk hkp
    have h3 : (r+1)*(r+2)*(r+3)/2 ≤ D p k (p+2) := by
      nlinarith only [h1,h2,hr]
    push_cast
    dsimp only [r] at h3
    nlinarith only [h3]
  | succ n hn ih =>
    have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
    have hn' : (p : ℝ)+2 ≤ n := by exact_mod_cast hn
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
    let s := (n : ℝ)-p
    let x := (n : ℝ)-k
    let y := (n : ℝ)+k
    let v := (n : ℝ)+p+1
    have hs : 2 ≤ s := by dsimp [s]; linarith only [hn']
    have hx : s ≤ x := by dsimp [s,x]; linarith only [hkp']
    have hy : s+5 ≤ y := by dsimp [s,y]; linarith only [hp',hk']
    have hv : s+9 ≤ v := by dsimp [s,v]; linarith only [hp']
    have hx0 : 0 < x := by linarith only [hs,hx]
    have hy0 : 0 < y := by linarith only [hs,hy]
    have hs0 : 0 < s := by linarith only [hs]
    have hv0 : 0 < v := by linarith only [hv,hs]
    have hcross := cubic_growth_cross s x y v hs hx hy hv
    have hcross' := mul_le_mul_of_nonneg_right hcross (show 0 ≤ (x+1)*(x+2)/2 by positivity)
    have hstep := d_target_step_identity p k n hk hkp (by omega)
    have he1 : (n : ℝ)^2-(k : ℝ)^2 = x*y := by dsimp [x,y]; ring
    have he2 : ((n : ℝ)+1)^2-(k : ℝ)^2 = (x+1)*(y+1) := by dsimp [x,y]; ring
    rw [he1,he2] at hstep
    change D p k (n+1)*s*((x+1)*(y+1)) = D p k n*v*(x*y) at hstep
    have hi : x*(x+1)*(x+2)/2 ≤ D p k n := by
      dsimp only [x]
      have he : (n : ℝ)-k+1 = (n : ℝ)+1-k := by ring
      have he' : (n : ℝ)-k+2 = (n : ℝ)+2-k := by ring
      rw [he,he']
      exact ih
    have hmul := mul_le_mul_of_nonneg_right hi (show 0 ≤ v*(x*y) by positivity)
    push_cast
    have hgoal : (n : ℝ)+1-k = x+1 := by dsimp [x]; ring
    have hgoal' : (n : ℝ)+1+1-k = x+2 := by dsimp [x]; ring
    have hgoal'' : (n : ℝ)+1+2-k = x+3 := by dsimp [x]; ring
    rw [hgoal,hgoal',hgoal'']
    by_contra hbad
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hbad) (show 0 < s*((x+1)*(y+1)) by positivity)
    nlinarith only [hcross',hstep,hmul,hlt]

/-- Dominate the four-factor envelope even at a larger effective degree. -/
theorem four_sparse_weight_rows (p q k : ℕ) (hp : 4 ≤ p) (hq : p < q)
    (hk : 0 < k) (hkp : k ≤ p) :
    let r := (q : ℝ)+1-k
    let K := r*(r+1)*(r+2)/6
    let V := r*(r-1)/2
    K+V+4*r-1 ≤ D p k (q+1) ∧
    3*K+2*V+3*r ≤ D p k (q+2) ∧
    3*K+V+r ≤ D p k (q+3) ∧ K ≤ D p k (q+4) := by
  let r := (q : ℝ)+1-k
  let K := r*(r+1)*(r+2)/6
  let V := r*(r-1)/2
  have hq' : (p : ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q by omega)
  have hk' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hr : 2 ≤ r := by dsimp [r]; linarith only [hq',hk']
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hV : 0 ≤ V := by dsimp [V]; exact div_nonneg (mul_nonneg hr0 (by linarith only [hr])) (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h1 := d_ge_cubic_distance p k (q+1) hp hk hkp (by omega)
  have h2 := d_ge_cubic_distance p k (q+2) hp hk hkp (by omega)
  push_cast at h1 h2
  have h1' : r*(r+1)*(r+2)/2 ≤ D p k (q+1) := by dsimp [r]; nlinarith only [h1]
  have h2' : (r+1)*(r+2)*(r+3)/2 ≤ D p k (q+2) := by dsimp [r]; nlinarith only [h2]
  have hfirst : K+V+4*r-1 ≤ D p k (q+1) := by
    dsimp only [K,V]
    nlinarith only [h1',mul_nonneg (show 0 ≤ r-2 by linarith only [hr]) (show 0 ≤ 2*r^2+7*r-3 by nlinarith only [hr,sq_nonneg r])]
  have hsecond : 3*K+2*V+3*r ≤ D p k (q+2) := by
    dsimp only [K,V]
    nlinarith only [h2',sq_nonneg r,hr]
  have h3 := d_target_mono p k (q+2) (q+3) hk hkp (by omega) (by omega)
  have h4 := d_target_mono p k (q+2) (q+4) hk hkp (by omega) (by omega)
  change K+V+4*r-1 ≤ _ ∧ 3*K+2*V+3*r ≤ _ ∧ 3*K+V+r ≤ _ ∧ K ≤ _
  exact ⟨hfirst,hsecond,by linarith only [hsecond,h3,hV,hr],by linarith only [hsecond,h4,hV,hK,hr]⟩

/-- Four adjacent high-degree terms at arbitrary total degree. -/
theorem polynomial_four_sparse_tail_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 4 ≤ p)
    (hd : p+4 ≤ P.natDegree) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (hs : ∀ j, p < j → j+3 < P.natDegree → P.coeff j = 0)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hd4 : P.natDegree = p+4
  · exact polynomial_degree_p_add_four_goodman P p hp hd4 h0 hv n hn
  let q := P.natDegree-4
  have hq : p < q := by dsimp [q]; omega
  have hdq : P.natDegree = q+4 := by dsimp [q]; omega
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  let K := hornerMoment (jetPrefix (jetPrefix b)) q
  let V := hornerSecondMoment b q
  let W := hornerMoment b q
  let M := hornerMass b q
  obtain ⟨hM,hW⟩ := horner_majorants_sum b q
  have hV := horner_second_moment_sum b q
  have hK := double_prefix_horner_moment b q
  have hb0 : b 0 = 0 := by simp [b,h0]
  rw [Finset.sum_range_succ'] at hM hW hV hK
  simp only [hb0,mul_zero,add_zero] at hM hW hV hK
  have hzero (j : ℕ) (hj : j ∈ Finset.range q) (hjp : j ∉ Finset.range p) : b (j+1) = 0 := by
    have hjq := Finset.mem_range.mp hj
    have hnp : ¬j < p := fun h => hjp (Finset.mem_range.mpr h)
    dsimp [b]
    rw [hs (j+1) (by omega) (by omega),norm_zero]
  have hlin (a c e f : ℝ) : a*K+c*V+e*W+f*M =
      ∑ j ∈ Finset.range p,
      (a*(((q : ℝ)+1-((j+1 : ℕ) : ℝ))*((q : ℝ)+2-((j+1 : ℕ) : ℝ))*((q : ℝ)+3-((j+1 : ℕ) : ℝ))/6)+
       c*(((q : ℝ)-((j+1 : ℕ) : ℝ))*((q : ℝ)+1-((j+1 : ℕ) : ℝ))/2)+e*((q : ℝ)+1-((j+1 : ℕ) : ℝ))+f)*b (j+1) := by
    dsimp only [K,V,W,M]
    rw [hK,hV,hW,hM,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    calc
      _ = ∑ j ∈ Finset.range q,
        (a*(((q : ℝ)+1-((j+1 : ℕ) : ℝ))*((q : ℝ)+2-((j+1 : ℕ) : ℝ))*((q : ℝ)+3-((j+1 : ℕ) : ℝ))/6)+
         c*(((q : ℝ)-((j+1 : ℕ) : ℝ))*((q : ℝ)+1-((j+1 : ℕ) : ℝ))/2)+e*((q : ℝ)+1-((j+1 : ℕ) : ℝ))+f)*b (j+1) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.range_mono hq.le)
        intro j hj hjp
        rw [hzero j hj hjp,mul_zero]
  have hr := four_pair_block_rows b q (by omega)
  change pairBlockEnvelope q 2 b (q+1) = K+V+4*W-M ∧
    pairBlockEnvelope q 2 b (q+2) = 3*K+2*V+3*W ∧
    pairBlockEnvelope q 2 b (q+3) = 3*K+V+W ∧ pairBlockEnvelope q 2 b (q+4) = K at hr
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P q 2 (by omega) hder (valence_monotone hq.le hv) n (by omega)
  change ‖P.coeff n‖ ≤ pairBlockEnvelope q 2 b n at h
  by_cases h1 : n = q+1
  · subst n
    apply h.trans
    rw [hr.1,show K+V+4*W-M = 1*K+1*V+4*W+(-1)*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (four_sparse_weight_rows p q (j+1) hp hq (by omega) hjp).1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h2 : n = q+2
  · subst n
    apply h.trans
    rw [hr.2.1,show 3*K+2*V+3*W = 3*K+2*V+3*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (four_sparse_weight_rows p q (j+1) hp hq (by omega) hjp).2.1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h3 : n = q+3
  · subst n
    apply h.trans
    rw [hr.2.2.1,show 3*K+V+W = 3*K+1*V+1*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (four_sparse_weight_rows p q (j+1) hp hq (by omega) hjp).2.2.1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h4 : n = q+4
  · subst n
    apply h.trans
    rw [hr.2.2.2,show K = 1*K+0*V+0*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (four_sparse_weight_rows p q (j+1) hp hq (by omega) hjp).2.2.2
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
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
