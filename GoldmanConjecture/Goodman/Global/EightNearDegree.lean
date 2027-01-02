module

public import Goodman.Global.SevenNearUniform

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem sextuple_prefix_horner_moment (b : ℕ → ℝ) (p : ℕ) :
    hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) p = ∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)*((p : ℝ)+7-j)/5040)*b j := by
  induction p with
  | zero => norm_num [hornerMoment,jetPrefix]
  | succ p ih =>
    have hM : hornerMass (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) (p+1) =
        hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) (p+1) :=
      (prefix_horner_moments (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) (p+1)).1
    rw [hornerMoment,ih,hM,quintuple_prefix_horner_moment,
      Finset.sum_range_succ (f := fun j : ℕ => (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)/720)*b j) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)/5040)*b j) (n := p+1)]
    have he : (∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)*((p : ℝ)+7-j)/5040)*b j) +
        (∑ j ∈ Finset.range (p+1), (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)/720)*b j) =
        ∑ j ∈ Finset.range (p+1), (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)/5040)*b j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    push_cast at he ⊢
    linarith only [he]

set_option maxHeartbeats 4000000 in
theorem eight_pair_block_rows (b : ℕ → ℝ) (p : ℕ) (hp : 5 ≤ p) :
    let M := hornerMass b p
    let W := hornerMoment b p
    let V := hornerSecondMoment b p
    let K := hornerMoment (jetPrefix (jetPrefix b)) p
    let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
    let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
    let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) p
    let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) p
    pairBlockEnvelope p 6 b (p+1) = -129*H+63*J+111*K+L-M+T-49*V-38*W ∧
    pairBlockEnvelope p 6 b (p+2) = -72*H+57*J+39*K+6*L+7*T-10*V-9*W ∧
    pairBlockEnvelope p 6 b (p+3) = -30*H+42*J+9*K+15*L+21*T-V-W ∧
    pairBlockEnvelope p 6 b (p+4) = -8*H+22*J+K+20*L+35*T ∧
    pairBlockEnvelope p 6 b (p+5) = -H+7*J+15*L+35*T ∧
    pairBlockEnvelope p 6 b (p+6) = J+6*L+21*T ∧
    pairBlockEnvelope p 6 b (p+7) = L+7*T ∧
    pairBlockEnvelope p 6 b (p+8) = T := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, p = t+5 := ⟨p-5,by omega⟩
  subst p
  let v := jetPrefix b
  let a := jetPrefix v
  let c := jetPrefix a
  let w := jetPrefix c
  let y := jetPrefix w
  let x := jetPrefix y
  let M := hornerMass b (t+5)
  let W := hornerMoment b (t+5)
  let V := hornerSecondMoment b (t+5)
  let K := hornerMoment (jetPrefix (jetPrefix b)) (t+5)
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) (t+5)
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) (t+5)
  let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) (t+5)
  let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) (t+5)
  have hM : hornerMass v (t+5) = W := (prefix_horner_moments b (t+5)).1
  have hW : hornerMoment v (t+5) = V+W := (prefix_horner_moments b (t+5)).2
  have hV : hornerSecondMoment v (t+5) = K-V-W := by
    have hh := (prefix_horner_moments v (t+5)).2
    change K = hornerSecondMoment v (t+5)+hornerMoment v (t+5) at hh
    linarith only [hh,hW]
  have hstep (d : ℕ → ℝ) (j : ℕ) : jetPrefix d (j+1) = jetPrefix d j+d (j+1) := by
    simpa only [jetPrefix_eq_mass] using (show hornerMass d (j+1) = hornerMass d j+d (j+1) from rfl)
  have hv0 : v (t+5) = M := jetPrefix_eq_mass b (t+5)
  have ha0 : a (t+5) = W := by
    change jetPrefix v (t+5) = W
    rw [jetPrefix_eq_mass,hM]
  have hc0 : c (t+5) = V+W := by
    change jetPrefix (jetPrefix v) (t+5) = V+W
    rw [jetPrefix_eq_mass,(prefix_horner_moments v (t+5)).1,hW]
  have hw0 : w (t+5) = K := by
    change jetPrefix (jetPrefix (jetPrefix v)) (t+5) = K
    exact (jetPrefix_eq_mass (jetPrefix (jetPrefix v)) (t+5)).trans ((prefix_horner_moments (jetPrefix v) (t+5)).1)
  have hy0 : y (t+5) = H := by
    change jetPrefix w (t+5) = H
    exact (jetPrefix_eq_mass w (t+5)).trans ((prefix_horner_moments c (t+5)).1)
  have ha1 : a (t+4) = -M+W := by
    have hh := hstep v (t+4)
    change a (t+5) = a (t+4)+v (t+5) at hh
    linarith only [hh,ha0,hv0]
  have hc1 : c (t+4) = V := by
    have hh := hstep a (t+4)
    change c (t+5) = c (t+4)+a (t+5) at hh
    linarith only [hh,hc0,ha0]
  have hw1 : w (t+4) = K-V-W := by
    have hh := hstep c (t+4)
    change w (t+5) = w (t+4)+c (t+5) at hh
    linarith only [hh,hw0,hc0]
  have hy1 : y (t+4) = H-K := by
    have hh := hstep w (t+4)
    change y (t+5) = y (t+4)+w (t+5) at hh
    linarith only [hh,hy0,hw0]
  have hc2 : c (t+3) = M+V-W := by
    have hh := hstep a (t+3)
    change c (t+4) = c (t+3)+a (t+4) at hh
    linarith only [hh,hc1,ha1]
  have hw2 : w (t+3) = K-2*V-W := by
    have hh := hstep c (t+3)
    change w (t+4) = w (t+3)+c (t+4) at hh
    linarith only [hh,hw1,hc1]
  have hy2 : y (t+3) = H-2*K+V+W := by
    have hh := hstep w (t+3)
    change y (t+4) = y (t+3)+w (t+4) at hh
    linarith only [hh,hy1,hw1]
  have hw3 : w (t+2) = K-M-3*V := by
    have hh := hstep c (t+2)
    change w (t+3) = w (t+2)+c (t+3) at hh
    linarith only [hh,hw2,hc2]
  have hy3 : y (t+2) = H-3*K+3*V+2*W := by
    have hh := hstep w (t+2)
    change y (t+3) = y (t+2)+w (t+3) at hh
    linarith only [hh,hy2,hw2]
  have hy4 : y (t+1) = H-4*K+M+6*V+2*W := by
    have hh := hstep w (t+1)
    change y (t+2) = y (t+1)+w (t+2) at hh
    linarith only [hh,hy3,hw3]
  have hx0 : x (t+5) = J := by
    change jetPrefix y (t+5) = J
    exact (jetPrefix_eq_mass y (t+5)).trans ((prefix_horner_moments w (t+5)).1)
  have hx1 : x (t+4) = -H+J := by
    have hh := hstep y (t+4)
    change x (t+5) = x (t+4)+y (t+5) at hh
    linarith only [hh,hx0,hy0]
  have hx2 : x (t+3) = -2*H+J+K := by
    have hh := hstep y (t+3)
    change x (t+4) = x (t+3)+y (t+4) at hh
    linarith only [hh,hx1,hy1]
  have hx3 : x (t+2) = -3*H+J+3*K-V-W := by
    have hh := hstep y (t+2)
    change x (t+3) = x (t+2)+y (t+3) at hh
    linarith only [hh,hx2,hy2]
  have hx4 : x (t+1) = -4*H+J+6*K-4*V-3*W := by
    have hh := hstep y (t+1)
    change x (t+2) = x (t+1)+y (t+2) at hh
    linarith only [hh,hx3,hy3]
  have hx5 : x t = -5*H+J+10*K-M-10*V-5*W := by
    have hh := hstep y t
    change x (t+1) = x t+y (t+1) at hh
    linarith only [hh,hx4,hy4]
  have hbase (j : ℕ) (hj : j ≤ t+5) : pairBlockBase (t+5) x j = x j := by
    rw [pairBlockBase,ite_eq_left hj]
  have hbase_hi (j : ℕ) (hj : t+7 < j) : pairBlockBase (t+5) x j = 0 := by
    rw [pairBlockBase,ite_eq_right (show ¬j ≤ t+5 by omega),ite_eq_right (show j ≠ t+5+1 by omega),ite_eq_right (show j ≠ t+5+2 by omega)]
  have hlow : pairBlockEnvelope (t+5) 5 v (t+5) = -80*H+32*J+80*K-M-40*V-30*W := by
    change (((((pairBlockBase (t+5) x t+pairBlockBase (t+5) x (t+1))+(pairBlockBase (t+5) x (t+1)+pairBlockBase (t+5) x (t+2)))+((pairBlockBase (t+5) x (t+1)+pairBlockBase (t+5) x (t+2))+(pairBlockBase (t+5) x (t+2)+pairBlockBase (t+5) x (t+3))))+(((pairBlockBase (t+5) x (t+1)+pairBlockBase (t+5) x (t+2))+(pairBlockBase (t+5) x (t+2)+pairBlockBase (t+5) x (t+3)))+((pairBlockBase (t+5) x (t+2)+pairBlockBase (t+5) x (t+3))+(pairBlockBase (t+5) x (t+3)+pairBlockBase (t+5) x (t+4)))))+((((pairBlockBase (t+5) x (t+1)+pairBlockBase (t+5) x (t+2))+(pairBlockBase (t+5) x (t+2)+pairBlockBase (t+5) x (t+3)))+((pairBlockBase (t+5) x (t+2)+pairBlockBase (t+5) x (t+3))+(pairBlockBase (t+5) x (t+3)+pairBlockBase (t+5) x (t+4))))+(((pairBlockBase (t+5) x (t+2)+pairBlockBase (t+5) x (t+3))+(pairBlockBase (t+5) x (t+3)+pairBlockBase (t+5) x (t+4)))+((pairBlockBase (t+5) x (t+3)+pairBlockBase (t+5) x (t+4))+(pairBlockBase (t+5) x (t+4)+pairBlockBase (t+5) x (t+5)))))) = _
    rw [hbase t (by omega),hbase (t+1) (by omega),hbase (t+2) (by omega),hbase (t+3) (by omega),hbase (t+4) (by omega),hbase (t+5) (by omega),hx0,hx1,hx2,hx3,hx4,hx5]
    ring
  have hz : pairBlockEnvelope (t+5) 5 v (t+13) = 0 := by
    change (((((pairBlockBase (t+5) x (t+8)+pairBlockBase (t+5) x (t+9))+(pairBlockBase (t+5) x (t+9)+pairBlockBase (t+5) x (t+10)))+((pairBlockBase (t+5) x (t+9)+pairBlockBase (t+5) x (t+10))+(pairBlockBase (t+5) x (t+10)+pairBlockBase (t+5) x (t+11))))+(((pairBlockBase (t+5) x (t+9)+pairBlockBase (t+5) x (t+10))+(pairBlockBase (t+5) x (t+10)+pairBlockBase (t+5) x (t+11)))+((pairBlockBase (t+5) x (t+10)+pairBlockBase (t+5) x (t+11))+(pairBlockBase (t+5) x (t+11)+pairBlockBase (t+5) x (t+12)))))+((((pairBlockBase (t+5) x (t+9)+pairBlockBase (t+5) x (t+10))+(pairBlockBase (t+5) x (t+10)+pairBlockBase (t+5) x (t+11)))+((pairBlockBase (t+5) x (t+10)+pairBlockBase (t+5) x (t+11))+(pairBlockBase (t+5) x (t+11)+pairBlockBase (t+5) x (t+12))))+(((pairBlockBase (t+5) x (t+10)+pairBlockBase (t+5) x (t+11))+(pairBlockBase (t+5) x (t+11)+pairBlockBase (t+5) x (t+12)))+((pairBlockBase (t+5) x (t+11)+pairBlockBase (t+5) x (t+12))+(pairBlockBase (t+5) x (t+12)+pairBlockBase (t+5) x (t+13)))))) = 0
    norm_num [hbase_hi (t+8) (by omega),hbase_hi (t+9) (by omega),hbase_hi (t+10) (by omega),hbase_hi (t+11) (by omega),hbase_hi (t+12) (by omega),hbase_hi (t+13) (by omega)]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := seven_pair_block_rows v (t+5) (by omega)
  change pairBlockEnvelope (t+5) 5 v (t+6) = 31*J+L-49*H+T+hornerMass v (t+5)+31*hornerSecondMoment v (t+5)+22*hornerMoment v (t+5) at h1
  rw [hM] at h1
  rw [hW] at h1
  rw [hV] at h1
  change pairBlockEnvelope (t+5) 5 v (t+7) = 26*J+5*L-23*H+6*T+8*hornerSecondMoment v (t+5)+7*hornerMoment v (t+5) at h2
  rw [hW] at h2
  rw [hV] at h2
  change pairBlockEnvelope (t+5) 5 v (t+8) = 16*J+10*L-7*H+15*T+hornerSecondMoment v (t+5)+hornerMoment v (t+5) at h3
  rw [hW] at h3
  rw [hV] at h3
  change pairBlockEnvelope (t+5) 5 v (t+9) = 6*J+10*L-H+20*T at h4
  change pairBlockEnvelope (t+5) 5 v (t+10) = J+5*L+15*T at h5
  change pairBlockEnvelope (t+5) 5 v (t+11) = L+6*T at h6
  change pairBlockEnvelope (t+5) 5 v (t+12) = T at h7
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change pairBlockEnvelope (t+5) 5 v (t+5)+pairBlockEnvelope (t+5) 5 v (t+6) = _
    rw [hlow,h1]
    ring
  · change pairBlockEnvelope (t+5) 5 v (t+6)+pairBlockEnvelope (t+5) 5 v (t+7) = _
    rw [h1,h2]
    ring
  · change pairBlockEnvelope (t+5) 5 v (t+7)+pairBlockEnvelope (t+5) 5 v (t+8) = _
    rw [h2,h3]
    ring
  · change pairBlockEnvelope (t+5) 5 v (t+8)+pairBlockEnvelope (t+5) 5 v (t+9) = _
    rw [h3,h4]
    ring
  · change pairBlockEnvelope (t+5) 5 v (t+9)+pairBlockEnvelope (t+5) 5 v (t+10) = _
    rw [h4,h5]
    ring
  · change pairBlockEnvelope (t+5) 5 v (t+10)+pairBlockEnvelope (t+5) 5 v (t+11) = _
    rw [h5,h6]
    ring
  · change pairBlockEnvelope (t+5) 5 v (t+11)+pairBlockEnvelope (t+5) 5 v (t+12) = _
    rw [h6,h7]
    ring
  · change pairBlockEnvelope (t+5) 5 v (t+12)+pairBlockEnvelope (t+5) 5 v (t+13) = _
    rw [h7,hz]
    ring

def eightPairWeight (R : ℝ) (i : ℕ) : ℝ :=
  match i with
  | 1 => R^7/5040+R^6/180+209*R^5/360+5*R^4/36+3787*R^3/720-103*R^2/90+1747*R/420-1
  | 2 => R^7/720+3*R^6/80+607*R^5/720+167*R^4/48+833*R^3/90+599*R^2/60+22*R/5
  | 3 => R^7/240+13*R^6/120+167*R^5/120+85*R^4/12+4249*R^3/240+2497*R^2/120+89*R/10
  | 4 => R^7/144+25*R^6/144+1307*R^5/720+1291*R^4/144+199*R^3/9+931*R^2/36+166*R/15
  | 5 => R^7/144+R^6/6+571*R^5/360+89*R^4/12+2557*R^3/144+245*R^2/12+173*R/20
  | 6 => R^7/240+23*R^6/240+69*R^5/80+185*R^4/48+134*R^3/15+201*R^2/20+21*R/5
  | 7 => R^7/720+11*R^6/360+19*R^5/72+41*R^4/36+1849*R^3/720+1019*R^2/360+7*R/6
  | 8 => R^7/5040+R^6/240+5*R^5/144+7*R^4/48+29*R^3/90+7*R^2/20+R/7
  | _ => 0

set_option maxHeartbeats 4000000 in
theorem eight_pair_block_sum (b : ℕ → ℝ) (p : ℕ) (hp : 5 ≤ p) (hb : b 0 = 0)
    (i : ℕ) (hi : 0 < i) (hi' : i ≤ 8) :
    pairBlockEnvelope p 6 b (p+i) = ∑ j ∈ Finset.range p, eightPairWeight ((p : ℝ)+1-((j+1 : ℕ) : ℝ)) i * b (j+1) := by
  let M := hornerMass b p
  let W := hornerMoment b p
  let V := hornerSecondMoment b p
  let K := hornerMoment (jetPrefix (jetPrefix b)) p
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
  let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) p
  let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) p
  obtain ⟨hM,hW⟩ := horner_majorants_sum b p
  have hV := horner_second_moment_sum b p
  have hK := double_prefix_horner_moment b p
  have hH := triple_prefix_horner_moment b p
  have hJ := quadruple_prefix_horner_moment b p
  have hL := quintuple_prefix_horner_moment b p
  have hT := sextuple_prefix_horner_moment b p
  rw [Finset.sum_range_succ'] at hM hW hV hK hH hJ hL hT
  simp only [hb,mul_zero,add_zero] at hM hW hV hK hH hJ hL hT
  have hlin (t z a e c d f g : ℝ) : t*T+z*L+a*J+e*H+c*K+d*V+f*W+g*M =
      ∑ j ∈ Finset.range p, (t*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))/5040)+z*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))/720)+a*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))/120)+e*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))/24)+c*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))/6)+d*(((p : ℝ)-((j+1 : ℕ) : ℝ))*((p : ℝ)+1-((j+1 : ℕ) : ℝ))/2)+f*((p : ℝ)+1-((j+1 : ℕ) : ℝ))+g*(1))*b (j+1) := by
    dsimp only [T,L,J,H,K,V,W,M]
    rw [hT,hL,hJ,hH,hK,hV,hW,hM,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := eight_pair_block_rows b p hp
  interval_cases i
  · change pairBlockEnvelope p 6 b (p+1) = -129*H+63*J+111*K+L-M+T-49*V-38*W at h1
    rw [h1,show -129*H+63*J+111*K+L-M+T-49*V-38*W = (1)*T+(1)*L+(63)*J+(-129)*H+(111)*K+(-49)*V+(-38)*W+(-1)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eightPairWeight]
    ring
  · change pairBlockEnvelope p 6 b (p+2) = -72*H+57*J+39*K+6*L+7*T-10*V-9*W at h2
    rw [h2,show -72*H+57*J+39*K+6*L+7*T-10*V-9*W = (7)*T+(6)*L+(57)*J+(-72)*H+(39)*K+(-10)*V+(-9)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eightPairWeight]
    ring
  · change pairBlockEnvelope p 6 b (p+3) = -30*H+42*J+9*K+15*L+21*T-V-W at h3
    rw [h3,show -30*H+42*J+9*K+15*L+21*T-V-W = (21)*T+(15)*L+(42)*J+(-30)*H+(9)*K+(-1)*V+(-1)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eightPairWeight]
    ring
  · change pairBlockEnvelope p 6 b (p+4) = -8*H+22*J+K+20*L+35*T at h4
    rw [h4,show -8*H+22*J+K+20*L+35*T = (35)*T+(20)*L+(22)*J+(-8)*H+(1)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eightPairWeight]
    ring
  · change pairBlockEnvelope p 6 b (p+5) = -H+7*J+15*L+35*T at h5
    rw [h5,show -H+7*J+15*L+35*T = (35)*T+(15)*L+(7)*J+(-1)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eightPairWeight]
    ring
  · change pairBlockEnvelope p 6 b (p+6) = J+6*L+21*T at h6
    rw [h6,show J+6*L+21*T = (21)*T+(6)*L+(1)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eightPairWeight]
    ring
  · change pairBlockEnvelope p 6 b (p+7) = L+7*T at h7
    rw [h7,show L+7*T = (7)*T+(1)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eightPairWeight]
    ring
  · change pairBlockEnvelope p 6 b (p+8) = T at h8
    rw [h8,show T = (1)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eightPairWeight]
    ring

theorem choose_eight_real (n : ℕ) (hn : 8 ≤ n) :
    40320*(n.choose 8 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3)*((n : ℝ)-4)*((n : ℝ)-5)*((n : ℝ)-6)*((n : ℝ)-7) := by
  have hs : (n.choose 8 : ℝ)*8 = (n.choose 7 : ℝ)*((n : ℝ)-7) := by
    have he : (n.choose 8 : ℝ)*((7+1 : ℕ) : ℝ) = (n.choose 7 : ℝ)*((n-7 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n 7
    rw [Nat.cast_sub (by omega : 7 ≤ n)] at he
    norm_num at he
    exact he
  have h7 := choose_seven_real n (by omega)
  have hh := congrArg (fun a : ℝ => a*((n : ℝ)-7)) h7
  nlinarith only [hs,hh]

theorem d_first_ge_eight_pair_weight (p k r : ℕ) (hp : 12 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) :
    eightPairWeight (r : ℝ) 1 ≤ D p k (p+1) := by
  let R : ℝ := r
  have hr1 : 1 ≤ r := by omega
  have hR : 0 < R := by dsimp only [R]; exact_mod_cast (show 0 < r by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrel := d_first_choose_previous p k r hk hkp hr
  change R*D p k (p+1) = _ at hrel
  change eightPairWeight R 1 ≤ D p k (p+1)
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [hrel]
  by_cases hsmall : r ≤ 11
  · have hC : ((25 : ℕ).choose (r-1) : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (r-1) (show 25 ≤ 2*p+1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    have hkmin : (13 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 13 ≤ r+k by omega)
    dsimp only [R]
    interval_cases r <;> norm_num [eightPairWeight,Nat.choose] at hmul hkmin ⊢ <;> linarith only [hmul,hkmin]
  have hR12 : (12 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast (show 12 ≤ r by omega)
  have hc : ∀ j : ℕ, 8 ≤ j → j ≤ p → (2*p+1).choose 8 ≤ (2*p+1).choose j := by
    intro j hj hjp
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j+1 = 8
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hC : ((2*r+1).choose 8 : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose 8 (show 2*r+1 ≤ 2*p+1 by omega)).trans (hc (r-1) (by omega) (by omega))
  have hmul := mul_le_mul hk' hC (by positivity : 0 ≤ ((2*r+1).choose 8 : ℝ)) (by positivity : 0 ≤ (k : ℝ))
  have hpoly := choose_eight_real (2*r+1) (by omega)
  push_cast at hpoly
  change 40320*((2*r+1).choose 8 : ℝ) = (2*R+1)*(2*R+1-1)*(2*R+1-2)*(2*R+1-3)*(2*R+1-4)*(2*R+1-5)*(2*R+1-6)*(2*R+1-7) at hpoly
  have hdiff : 0 ≤ 504*(R-12)^8+43040*(R-12)^7+1579536*(R-12)^6+32303264*(R-12)^5+397707576*(R-12)^4+2948395520*(R-12)^3+12190350144*(R-12)^2+21705137856*(R-12)+121201920 := by
    have ht : 0 ≤ R-12 := sub_nonneg.mpr hR12
    positivity
  change R*(R^7/5040+R^6/180+209*R^5/360+5*R^4/36+3787*R^3/720-103*R^2/90+1747*R/420-1) ≤ _
  have hgap : R*(R^7/5040+R^6/180+209*R^5/360+5*R^4/36+3787*R^3/720-103*R^2/90+1747*R/420-1) ≤
      2*((2*r+1).choose 8 : ℝ) := by
    nlinarith only [hpoly,hdiff]
  exact hgap.trans (by linarith only [hmul])

theorem d_second_ge_12_first (p k : ℕ) (hp : 12 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    12*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (12 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hpos : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : 12*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ 2*(p : ℝ)-10 by linarith only [hp']),
      mul_nonneg (show 0 ≤ 2*(p : ℝ)-23 by linarith only [hp']) (show 0 ≤ 2*(p : ℝ)+2 by positivity)]
  have he := d_target_step_identity p k (p+1) hk hkp (by omega)
  push_cast at he
  have hh := mul_le_mul_of_nonneg_right hratio (d_nonneg p k (p+1) hkp (by omega))
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [he,hh,ht]

theorem d_second_ge_35_first (p k : ℕ) (hp : 35 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    35*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (35 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hpos : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : 35*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ 2*(p : ℝ)-33 by linarith only [hp']),
      mul_nonneg (show 0 ≤ 2*(p : ℝ)-69 by linarith only [hp']) (show 0 ≤ 2*(p : ℝ)+2 by positivity)]
  have he := d_target_step_identity p k (p+1) hk hkp (by omega)
  push_cast at he
  have hh := mul_le_mul_of_nonneg_right hratio (d_nonneg p k (p+1) hkp (by omega))
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [he,hh,ht]

set_option maxHeartbeats 4000000 in
theorem eight_pair_weight_le_12_first_bounded (R : ℝ) (hR : 1 ≤ R) (hR' : R ≤ 19) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 8) :
    eightPairWeight R i ≤ 12*eightPairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hy : 0 ≤ 19-R := sub_nonneg.mpr hR'
  interval_cases i
  · have h : 0 ≤ 342720+923400*(R-1)^1+950978*(R-1)^2+546665*(R-1)^3+147560*(R-1)^4+31850*(R-1)^5+182*(R-1)^6+5*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 201600+575136*(R-1)^1+626388*(R-1)^2+396144*(R-1)^3+109725*(R-1)^4+18819*(R-1)^5+9*(19-R)*(R-1)^6+435*(19-R)*(R-1)^5 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 131040+395964*(R-1)^1+450800*(R-1)^2+307573*(R-1)^3+84140*(R-1)^4+2194*(R-1)^5+23*(19-R)*(R-1)^6+1114*(19-R)*(R-1)^5 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 201600+566064*(R-1)^1+602980*(R-1)^2+372988*(R-1)^3+98245*(R-1)^4+4189*(R-1)^5+23*(19-R)*(R-1)^6+1079*(19-R)*(R-1)^5 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 342720+918696*(R-1)^1+938490*(R-1)^2+533379*(R-1)^3+140280*(R-1)^4+22998*(R-1)^5+9*(19-R)*(R-1)^6+372*(19-R)*(R-1)^5 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 443520+1174896*(R-1)^1+1188628*(R-1)^2+657440*(R-1)^3+174475*(R-1)^4+34979*(R-1)^5+217*(R-1)^6+5*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 478800+1265652*(R-1)^1+1278788*(R-1)^2+703199*(R-1)^3+187460*(R-1)^4+37058*(R-1)^5+392*(R-1)^6+11*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]

set_option maxHeartbeats 4000000 in
theorem eight_pair_weight_le_20_first_bounded (R : ℝ) (hR : 1 ≤ R) (hR' : R ≤ 34) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 8) :
    eightPairWeight R i ≤ 20*eightPairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hy : 0 ≤ 34-R := sub_nonneg.mpr hR'
  interval_cases i
  · have h : 0 ≤ 665280+1775880*(R-1)^1+1812258*(R-1)^2+1019977*(R-1)^3+273840*(R-1)^4+56770*(R-1)^5+462*(R-1)^6+13*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 524160+1427616*(R-1)^1+1487668*(R-1)^2+869456*(R-1)^3+236005*(R-1)^4+50711*(R-1)^5+1*(34-R)*(R-1)^6+26*(34-R)*(R-1)^5 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 453600+1248444*(R-1)^1+1312080*(R-1)^2+780885*(R-1)^3+210420*(R-1)^4+16971*(R-1)^5+15*(34-R)*(R-1)^6+915*(34-R)*(R-1)^5 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 524160+1418544*(R-1)^1+1464260*(R-1)^2+846300*(R-1)^3+224525*(R-1)^4+19491*(R-1)^5+15*(34-R)*(R-1)^6+880*(34-R)*(R-1)^5 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 665280+1771176*(R-1)^1+1799770*(R-1)^2+1006691*(R-1)^3+266560*(R-1)^4+54614*(R-1)^5+37*(R-1)^6+1*(34-R)*(R-1)^6 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 766080+2027376*(R-1)^1+2049908*(R-1)^2+1130752*(R-1)^3+300755*(R-1)^4+59899*(R-1)^5+497*(R-1)^6+13*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 801360+2118132*(R-1)^1+2140068*(R-1)^2+1176511*(R-1)^3+313740*(R-1)^4+61978*(R-1)^5+672*(R-1)^6+19*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]

set_option maxHeartbeats 4000000 in
theorem eight_pair_weight_le_35_first (R : ℝ) (hR : 1 ≤ R) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 8) :
    eightPairWeight R i ≤ 35*eightPairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  interval_cases i
  · have h : 0 ≤ 1270080+3374280*(R-1)^1+3427158*(R-1)^2+1907437*(R-1)^3+510615*(R-1)^4+103495*(R-1)^5+987*(R-1)^6+28*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 1128960+3026016*(R-1)^1+3102568*(R-1)^2+1756916*(R-1)^3+472780*(R-1)^4+98294*(R-1)^5+532*(R-1)^6+14*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 1058400+2846844*(R-1)^1+2926980*(R-1)^2+1668345*(R-1)^3+447195*(R-1)^4+93891*(R-1)^5+105*(R-1)^6 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 1128960+3016944*(R-1)^1+3079160*(R-1)^2+1733760*(R-1)^3+461300*(R-1)^4+95256*(R-1)^5+140*(R-1)^6 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 1270080+3369576*(R-1)^1+3414670*(R-1)^2+1894151*(R-1)^3+503335*(R-1)^4+101339*(R-1)^5+595*(R-1)^6+14*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 1370880+3625776*(R-1)^1+3664808*(R-1)^2+2018212*(R-1)^3+537530*(R-1)^4+106624*(R-1)^5+1022*(R-1)^6+28*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 1406160+3716532*(R-1)^1+3754968*(R-1)^2+2063971*(R-1)^3+550515*(R-1)^4+108703*(R-1)^5+1197*(R-1)^6+34*(R-1)^7 := by positivity
    norm_num [eightPairWeight]
    nlinarith only [h]

theorem eight_pair_weight_rows_uniform (p k i : ℕ) (hp : 12 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 8) :
    eightPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  have hcast : ((p+1-k : ℕ) : ℝ) = (p : ℝ)+1-k := by
    rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
  have h1 := d_first_ge_eight_pair_weight p k (p+1-k) hp hk hkp (by omega)
  rw [hcast] at h1
  by_cases h : i = 1
  · subst i
    exact h1
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : 1 ≤ (p : ℝ)+1-k := by linarith only [hkp']
  have h4 := d_target_mono p k (p+2) (p+i) hk hkp (by omega) (by omega)
  by_cases h35 : 35 ≤ p
  · have h2 := eight_pair_weight_le_35_first ((p : ℝ)+1-k) hR i (by omega) hi'
    have h3 := d_second_ge_35_first p k h35 hk hkp
    linarith only [h1,h2,h3,h4]
  by_cases h20 : 20 ≤ p
  · have hp' : (p : ℝ) ≤ 34 := by exact_mod_cast (show p ≤ 34 by omega)
    have h2 := eight_pair_weight_le_20_first_bounded ((p : ℝ)+1-k) hR (by linarith only [hp',hk']) i (by omega) hi'
    have h3 := d_second_ge_twenty_first p k h20 hk hkp
    linarith only [h1,h2,h3,h4]
  have hp' : (p : ℝ) ≤ 19 := by exact_mod_cast (show p ≤ 19 by omega)
  have h2 := eight_pair_weight_le_12_first_bounded ((p : ℝ)+1-k) hR (by linarith only [hp',hk']) i (by omega) hi'
  have h3 := d_second_ge_12_first p k hp hk hkp
  linarith only [h1,h2,h3,h4]

theorem polynomial_degree_le_p_add_eight_goodman_medium (P : Polynomial ℂ) (p : ℕ) (hp : 12 ≤ p)
    (hd : P.natDegree ≤ p+8) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+7
  · exact polynomial_degree_le_p_add_seven_goodman P p (by omega) hsmall h0 hv n hn
  by_cases hnd : n ≤ p+8
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 6 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 6 b n at h
    have he : p+(n-p) = n := by omega
    have hs := eight_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := eight_pair_weight_rows_uniform p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

theorem polynomial_degree_le_p_add_eight_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 11 ≤ p)
    (hd : P.natDegree ≤ p+8) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases h11 : p = 11
  · subst p
    exact valence_11_degree_19_goodman_all P (by omega) h0 hv n (by omega)
  exact polynomial_degree_le_p_add_eight_goodman_medium P p (by omega) hd h0 hv n hn

theorem polynomial_counterexample_degree_nine_lower (P : Polynomial ℂ) (p n : ℕ) (hp : 11 ≤ p)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+9 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_eight_goodman P p hp (by omega) h0 hv n hn)) hbad

end Goodman
end
end
