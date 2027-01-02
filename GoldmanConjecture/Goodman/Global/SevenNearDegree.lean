module

public import Goodman.Global.FiveNearTail

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem quintuple_prefix_horner_moment (b : ℕ → ℝ) (p : ℕ) :
    hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) p =
      ∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)/720)*b j := by
  induction p with
  | zero => norm_num [hornerMoment,jetPrefix]
  | succ p ih =>
    have hM : hornerMass (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) (p+1) =
        hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) (p+1) :=
      (prefix_horner_moments (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) (p+1)).1
    rw [hornerMoment,ih,hM,quadruple_prefix_horner_moment,
      Finset.sum_range_succ (f := fun j : ℕ => ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)*(((p+1 : ℕ) : ℝ)+5-j)/120)*b j) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)*(((p+1 : ℕ) : ℝ)+5-j)*(((p+1 : ℕ) : ℝ)+6-j)/720)*b j) (n := p+1)]
    have he : (∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)/720)*b j) +
        (∑ j ∈ Finset.range (p+1), ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)*(((p+1 : ℕ) : ℝ)+5-j)/120)*b j) =
        ∑ j ∈ Finset.range (p+1), ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)*(((p+1 : ℕ) : ℝ)+5-j)*(((p+1 : ℕ) : ℝ)+6-j)/720)*b j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    push_cast at he ⊢
    linarith only [he]


set_option maxHeartbeats 4000000 in
/-- Seven exterior factors as one restore of the certified six-factor rows. -/
theorem seven_pair_block_rows (b : ℕ → ℝ) (p : ℕ) (hp : 4 ≤ p) :
    let M := hornerMass b p
    let W := hornerMoment b p
    let V := hornerSecondMoment b p
    let K := hornerMoment (jetPrefix (jetPrefix b)) p
    let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
    let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
    let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) p
    pairBlockEnvelope p 5 b (p+1) = 31*H+J-49*K+L+M+31*V+22*W ∧
    pairBlockEnvelope p 5 b (p+2) = 26*H+5*J-23*K+6*L+8*V+7*W ∧
    pairBlockEnvelope p 5 b (p+3) = 16*H+10*J-7*K+15*L+V+W ∧
    pairBlockEnvelope p 5 b (p+4) = 6*H+10*J-K+20*L ∧
    pairBlockEnvelope p 5 b (p+5) = H+5*J+15*L ∧
    pairBlockEnvelope p 5 b (p+6) = J+6*L ∧
    pairBlockEnvelope p 5 b (p+7) = L := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, p = t+4 := ⟨p-4,by omega⟩
  subst p
  let v := jetPrefix b
  let a := jetPrefix v
  let c := jetPrefix a
  let w := jetPrefix c
  let y := jetPrefix w
  let M := hornerMass b (t+4)
  let W := hornerMoment b (t+4)
  let V := hornerSecondMoment b (t+4)
  let K := hornerMoment (jetPrefix (jetPrefix b)) (t+4)
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) (t+4)
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) (t+4)
  let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) (t+4)
  have hM : hornerMass v (t+4) = W := (prefix_horner_moments b (t+4)).1
  have hW : hornerMoment v (t+4) = V+W := (prefix_horner_moments b (t+4)).2
  have hV : hornerSecondMoment v (t+4) = K-V-W := by
    have hh := (prefix_horner_moments v (t+4)).2
    change K = hornerSecondMoment v (t+4)+hornerMoment v (t+4) at hh
    linarith only [hh,hW]
  have hstep (d : ℕ → ℝ) (j : ℕ) : jetPrefix d (j+1) = jetPrefix d j+d (j+1) := by
    simpa only [jetPrefix_eq_mass] using (show hornerMass d (j+1) = hornerMass d j+d (j+1) from rfl)
  have hv0 : v (t+4) = M := jetPrefix_eq_mass b (t+4)
  have ha0 : a (t+4) = W := by
    change jetPrefix v (t+4) = W
    rw [jetPrefix_eq_mass,hM]
  have hc0 : c (t+4) = V+W := by
    change jetPrefix (jetPrefix v) (t+4) = V+W
    rw [jetPrefix_eq_mass,(prefix_horner_moments v (t+4)).1,hW]
  have hw0 : w (t+4) = K := by
    change jetPrefix (jetPrefix (jetPrefix v)) (t+4) = K
    exact (jetPrefix_eq_mass (jetPrefix (jetPrefix v)) (t+4)).trans ((prefix_horner_moments (jetPrefix v) (t+4)).1)
  have hy0 : y (t+4) = H := by
    change jetPrefix w (t+4) = H
    exact (jetPrefix_eq_mass w (t+4)).trans ((prefix_horner_moments c (t+4)).1)
  have ha1 : a (t+3) = -M+W := by
    have hh := hstep v (t+3)
    change a (t+4) = a (t+3)+v (t+4) at hh
    linarith only [hh,ha0,hv0]
  have hc1 : c (t+3) = V := by
    have hh := hstep a (t+3)
    change c (t+4) = c (t+3)+a (t+4) at hh
    linarith only [hh,hc0,ha0]
  have hw1 : w (t+3) = K-V-W := by
    have hh := hstep c (t+3)
    change w (t+4) = w (t+3)+c (t+4) at hh
    linarith only [hh,hw0,hc0]
  have hy1 : y (t+3) = H-K := by
    have hh := hstep w (t+3)
    change y (t+4) = y (t+3)+w (t+4) at hh
    linarith only [hh,hy0,hw0]
  have hc2 : c (t+2) = M+V-W := by
    have hh := hstep a (t+2)
    change c (t+3) = c (t+2)+a (t+3) at hh
    linarith only [hh,hc1,ha1]
  have hw2 : w (t+2) = K-2*V-W := by
    have hh := hstep c (t+2)
    change w (t+3) = w (t+2)+c (t+3) at hh
    linarith only [hh,hw1,hc1]
  have hy2 : y (t+2) = H-2*K+V+W := by
    have hh := hstep w (t+2)
    change y (t+3) = y (t+2)+w (t+3) at hh
    linarith only [hh,hy1,hw1]
  have hw3 : w (t+1) = K-M-3*V := by
    have hh := hstep c (t+1)
    change w (t+2) = w (t+1)+c (t+2) at hh
    linarith only [hh,hw2,hc2]
  have hy3 : y (t+1) = H-3*K+3*V+2*W := by
    have hh := hstep w (t+1)
    change y (t+2) = y (t+1)+w (t+2) at hh
    linarith only [hh,hy2,hw2]
  have hy4 : y t = H-4*K+M+6*V+2*W := by
    have hh := hstep w t
    change y (t+1) = y t+w (t+1) at hh
    linarith only [hh,hy3,hw3]
  have hbase (j : ℕ) (hj : j ≤ t+4) : pairBlockBase (t+4) y j = y j := by
    rw [pairBlockBase,ite_eq_left hj]
  have hbase_hi (j : ℕ) (hj : t+6 < j) : pairBlockBase (t+4) y j = 0 := by
    rw [pairBlockBase,ite_eq_right (show ¬j ≤ t+4 by omega),ite_eq_right (show j ≠ t+4+1 by omega),ite_eq_right (show j ≠ t+4+2 by omega)]
  have hlow : pairBlockEnvelope (t+4) 4 v (t+4) = 16*H-32*K+M+24*V+16*W := by
    change ((((pairBlockBase (t+4) y t+pairBlockBase (t+4) y (t+1))+(pairBlockBase (t+4) y (t+1)+pairBlockBase (t+4) y (t+2)))+((pairBlockBase (t+4) y (t+1)+pairBlockBase (t+4) y (t+2))+(pairBlockBase (t+4) y (t+2)+pairBlockBase (t+4) y (t+3))))+(((pairBlockBase (t+4) y (t+1)+pairBlockBase (t+4) y (t+2))+(pairBlockBase (t+4) y (t+2)+pairBlockBase (t+4) y (t+3)))+((pairBlockBase (t+4) y (t+2)+pairBlockBase (t+4) y (t+3))+(pairBlockBase (t+4) y (t+3)+pairBlockBase (t+4) y (t+4))))) = _
    rw [hbase t (by omega),hbase (t+1) (by omega),hbase (t+2) (by omega),hbase (t+3) (by omega),hbase (t+4) (by omega),hy0,hy1,hy2,hy3,hy4]
    ring
  have hz : pairBlockEnvelope (t+4) 4 v (t+11) = 0 := by
    change ((((pairBlockBase (t+4) y (t+7)+pairBlockBase (t+4) y (t+8))+(pairBlockBase (t+4) y (t+8)+pairBlockBase (t+4) y (t+9)))+((pairBlockBase (t+4) y (t+8)+pairBlockBase (t+4) y (t+9))+(pairBlockBase (t+4) y (t+9)+pairBlockBase (t+4) y (t+10))))+(((pairBlockBase (t+4) y (t+8)+pairBlockBase (t+4) y (t+9))+(pairBlockBase (t+4) y (t+9)+pairBlockBase (t+4) y (t+10)))+((pairBlockBase (t+4) y (t+9)+pairBlockBase (t+4) y (t+10))+(pairBlockBase (t+4) y (t+10)+pairBlockBase (t+4) y (t+11))))) = 0
    norm_num [hbase_hi (t+7) (by omega),hbase_hi (t+8) (by omega),hbase_hi (t+9) (by omega),hbase_hi (t+10) (by omega),hbase_hi (t+11) (by omega)]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := six_pair_block_rows v (t+4) (by omega)
  change pairBlockEnvelope (t+4) 4 v (t+5) = L+J+15*H-17*hornerSecondMoment v (t+4)-10*hornerMoment v (t+4)-hornerMass v (t+4) at h1
  rw [hM] at h1
  rw [hW] at h1
  rw [hV] at h1
  change pairBlockEnvelope (t+4) 4 v (t+6) = 5*L+4*J+11*H-6*hornerSecondMoment v (t+4)-5*hornerMoment v (t+4) at h2
  rw [hW] at h2
  rw [hV] at h2
  change pairBlockEnvelope (t+4) 4 v (t+7) = 10*L+6*J+5*H-hornerSecondMoment v (t+4)-hornerMoment v (t+4) at h3
  rw [hW] at h3
  rw [hV] at h3
  change pairBlockEnvelope (t+4) 4 v (t+8) = 10*L+4*J+H at h4
  change pairBlockEnvelope (t+4) 4 v (t+9) = 5*L+J at h5
  change pairBlockEnvelope (t+4) 4 v (t+10) = L at h6
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change pairBlockEnvelope (t+4) 4 v (t+4)+pairBlockEnvelope (t+4) 4 v (t+5) = _
    rw [hlow,h1]
    ring
  · change pairBlockEnvelope (t+4) 4 v (t+5)+pairBlockEnvelope (t+4) 4 v (t+6) = _
    rw [h1,h2]
    ring
  · change pairBlockEnvelope (t+4) 4 v (t+6)+pairBlockEnvelope (t+4) 4 v (t+7) = _
    rw [h2,h3]
    ring
  · change pairBlockEnvelope (t+4) 4 v (t+7)+pairBlockEnvelope (t+4) 4 v (t+8) = _
    rw [h3,h4]
    ring
  · change pairBlockEnvelope (t+4) 4 v (t+8)+pairBlockEnvelope (t+4) 4 v (t+9) = _
    rw [h4,h5]
    ring
  · change pairBlockEnvelope (t+4) 4 v (t+9)+pairBlockEnvelope (t+4) 4 v (t+10) = _
    rw [h5,h6]
    ring
  · change pairBlockEnvelope (t+4) 4 v (t+10)+pairBlockEnvelope (t+4) 4 v (t+11) = _
    rw [h6,hz]
    ring

set_option maxHeartbeats 4000000 in
/-- Closed-form seven-factor envelope on a normalized initial jet. -/
theorem seven_pair_block_sum (b : ℕ → ℝ) (p : ℕ) (hp : 4 ≤ p) (hb : b 0 = 0)
    (i : ℕ) (hi : 0 < i) (hi' : i ≤ 7) :
    pairBlockEnvelope p 5 b (p+i) = ∑ j ∈ Finset.range p, sevenPairWeight ((p : ℝ)+1-((j+1 : ℕ) : ℝ)) i * b (j+1) := by
  let M := hornerMass b p
  let W := hornerMoment b p
  let V := hornerSecondMoment b p
  let K := hornerMoment (jetPrefix (jetPrefix b)) p
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
  let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) p
  obtain ⟨hM,hW⟩ := horner_majorants_sum b p
  have hV := horner_second_moment_sum b p
  have hK := double_prefix_horner_moment b p
  have hH := triple_prefix_horner_moment b p
  have hJ := quadruple_prefix_horner_moment b p
  have hL := quintuple_prefix_horner_moment b p
  rw [Finset.sum_range_succ'] at hM hW hV hK hH hJ hL
  simp only [hb,mul_zero,add_zero] at hM hW hV hK hH hJ hL
  have hlin (z a e c d f g : ℝ) : z*L+a*J+e*H+c*K+d*V+f*W+g*M =
      ∑ j ∈ Finset.range p, (z*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))/720)+a*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ)))/120)+
      e*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ)))/24)+
      c*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ)))/6)+
      d*((((p : ℝ)-((j+1 : ℕ) : ℝ))*((p : ℝ)+1-((j+1 : ℕ) : ℝ)))/2)+f*((p : ℝ)+1-((j+1 : ℕ) : ℝ))+g)*b (j+1) := by
    dsimp only [L,J,H,K,V,W,M]
    rw [hL,hJ,hH,hK,hV,hW,hM,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := seven_pair_block_rows b p hp
  interval_cases i
  · change pairBlockEnvelope p 5 b (p+1) = 31*H+J-49*K+L+M+31*V+22*W at h1
    rw [h1,show 31*H+J-49*K+L+M+31*V+22*W = (1)*L+(1)*J+(31)*H+(-49)*K+(31)*V+(22)*W+(1)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sevenPairWeight]
    ring
  · change pairBlockEnvelope p 5 b (p+2) = 26*H+5*J-23*K+6*L+8*V+7*W at h2
    rw [h2,show 26*H+5*J-23*K+6*L+8*V+7*W = (6)*L+(5)*J+(26)*H+(-23)*K+(8)*V+(7)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sevenPairWeight]
    ring
  · change pairBlockEnvelope p 5 b (p+3) = 16*H+10*J-7*K+15*L+V+W at h3
    rw [h3,show 16*H+10*J-7*K+15*L+V+W = (15)*L+(10)*J+(16)*H+(-7)*K+(1)*V+(1)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sevenPairWeight]
    ring
  · change pairBlockEnvelope p 5 b (p+4) = 6*H+10*J-K+20*L at h4
    rw [h4,show 6*H+10*J-K+20*L = (20)*L+(10)*J+(6)*H+(-1)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sevenPairWeight]
    ring
  · change pairBlockEnvelope p 5 b (p+5) = H+5*J+15*L at h5
    rw [h5,show H+5*J+15*L = (15)*L+(5)*J+(1)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sevenPairWeight]
    ring
  · change pairBlockEnvelope p 5 b (p+6) = J+6*L at h6
    rw [h6,show J+6*L = (6)*L+(1)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sevenPairWeight]
    ring
  · change pairBlockEnvelope p 5 b (p+7) = L at h7
    rw [h7,show L = (1)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sevenPairWeight]
    ring

theorem polynomial_degree_le_p_add_seven_goodman_large (P : Polynomial ℂ) (p : ℕ) (hp : 20 ≤ p)
    (hd : P.natDegree ≤ p+7) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+6
  · exact polynomial_degree_le_p_add_six_goodman P p (by omega) hsmall h0 hv n hn
  by_cases hnd : n ≤ p+7
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 5 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 5 b n at h
    have he : p+(n-p) = n := by omega
    have hs := seven_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := seven_pair_weight_rows_uniform p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))


/-- Any counterexample at valence at least twenty has at least eight extra degrees. -/
theorem polynomial_counterexample_degree_eight_lower (P : Polynomial ℂ) (p n : ℕ) (hp : 20 ≤ p)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+8 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_seven_goodman_large P p hp (by omega) h0 hv n hn)) hbad

end Goodman
end
end
