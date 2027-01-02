module

public import Goodman.Global.EightNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem septuple_prefix_horner_moment (b : ℕ → ℝ) (p : ℕ) :
    hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) p = ∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)*((p : ℝ)+7-j)*((p : ℝ)+8-j)/40320)*b j := by
  induction p with
  | zero => norm_num [hornerMoment,jetPrefix]
  | succ p ih =>
    have hM : hornerMass (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) (p+1) =
        hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) (p+1) :=
      (prefix_horner_moments (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) (p+1)).1
    rw [hornerMoment,ih,hM,sextuple_prefix_horner_moment,
      Finset.sum_range_succ (f := fun j : ℕ => (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)/5040)*b j) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)/40320)*b j) (n := p+1)]
    have he : (∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)*((p : ℝ)+7-j)*((p : ℝ)+8-j)/40320)*b j) +
        (∑ j ∈ Finset.range (p+1), (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)/5040)*b j) =
        ∑ j ∈ Finset.range (p+1), (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)/40320)*b j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    push_cast at he ⊢
    linarith only [he]

set_option maxHeartbeats 6000000 in
theorem nine_pair_block_rows (b : ℕ → ℝ) (p : ℕ) (hp : 6 ≤ p) :
    let M := hornerMass b p
    let W := hornerMoment b p
    let V := hornerSecondMoment b p
    let K := hornerMoment (jetPrefix (jetPrefix b)) p
    let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
    let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
    let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) p
    let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) p
    let U := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) p
    pairBlockEnvelope p 7 b (p+1) = 351*H-321*J-209*K+127*L+M+T+U+71*V+58*W ∧
    pairBlockEnvelope p 7 b (p+2) = 150*H-201*J-59*K+120*L+7*T+8*U+12*V+11*W ∧
    pairBlockEnvelope p 7 b (p+3) = 48*H-102*J-11*K+99*L+21*T+28*U+V+W ∧
    pairBlockEnvelope p 7 b (p+4) = 10*H-38*J-K+64*L+35*T+56*U ∧
    pairBlockEnvelope p 7 b (p+5) = H-9*J+29*L+35*T+70*U ∧
    pairBlockEnvelope p 7 b (p+6) = -J+8*L+21*T+56*U ∧
    pairBlockEnvelope p 7 b (p+7) = L+7*T+28*U ∧
    pairBlockEnvelope p 7 b (p+8) = T+8*U ∧
    pairBlockEnvelope p 7 b (p+9) = U := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, p = t+6 := ⟨p-6,by omega⟩
  subst p
  let v := jetPrefix b
  let a := jetPrefix v
  let c := jetPrefix a
  let w := jetPrefix c
  let y := jetPrefix w
  let x := jetPrefix y
  let z := jetPrefix x
  let M := hornerMass b (t+6)
  let W := hornerMoment b (t+6)
  let V := hornerSecondMoment b (t+6)
  let K := hornerMoment (jetPrefix (jetPrefix b)) (t+6)
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) (t+6)
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) (t+6)
  let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) (t+6)
  let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) (t+6)
  let U := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) (t+6)
  have hM : hornerMass v (t+6) = W := (prefix_horner_moments b (t+6)).1
  have hW : hornerMoment v (t+6) = V+W := (prefix_horner_moments b (t+6)).2
  have hV : hornerSecondMoment v (t+6) = K-V-W := by
    have hh := (prefix_horner_moments v (t+6)).2
    change K = hornerSecondMoment v (t+6)+hornerMoment v (t+6) at hh
    linarith only [hh,hW]
  have hstep (d : ℕ → ℝ) (j : ℕ) : jetPrefix d (j+1) = jetPrefix d j+d (j+1) := by
    simpa only [jetPrefix_eq_mass] using (show hornerMass d (j+1) = hornerMass d j+d (j+1) from rfl)
  have hv0 : v (t+6) = M := jetPrefix_eq_mass b (t+6)
  have ha0 : a (t+6) = W := by
    change jetPrefix v (t+6) = W
    rw [jetPrefix_eq_mass,hM]
  have hc0 : c (t+6) = V+W := by
    change jetPrefix (jetPrefix v) (t+6) = V+W
    rw [jetPrefix_eq_mass,(prefix_horner_moments v (t+6)).1,hW]
  have hw0 : w (t+6) = K := by
    change jetPrefix c (t+6) = K
    exact (jetPrefix_eq_mass c (t+6)).trans ((prefix_horner_moments a (t+6)).1)
  have hy0 : y (t+6) = H := by
    change jetPrefix w (t+6) = H
    exact (jetPrefix_eq_mass w (t+6)).trans ((prefix_horner_moments c (t+6)).1)
  have hx0 : x (t+6) = J := by
    change jetPrefix y (t+6) = J
    exact (jetPrefix_eq_mass y (t+6)).trans ((prefix_horner_moments w (t+6)).1)
  have hz0 : z (t+6) = L := by
    change jetPrefix x (t+6) = L
    exact (jetPrefix_eq_mass x (t+6)).trans ((prefix_horner_moments y (t+6)).1)
  have ha1 : a (t+5) = -M+W := by
    have hh := hstep v (t+5)
    change a (t+6) = a (t+5)+v (t+6) at hh
    linarith only [hh,ha0,hv0]
  have hc1 : c (t+5) = V := by
    have hh := hstep a (t+5)
    change c (t+6) = c (t+5)+a (t+6) at hh
    linarith only [hh,hc0,ha0]
  have hc2 : c (t+4) = M+V-W := by
    have hh := hstep a (t+4)
    change c (t+5) = c (t+4)+a (t+5) at hh
    linarith only [hh,hc1,ha1]
  have hw1 : w (t+5) = K-V-W := by
    have hh := hstep c (t+5)
    change w (t+6) = w (t+5)+c (t+6) at hh
    linarith only [hh,hw0,hc0]
  have hw2 : w (t+4) = K-2*V-W := by
    have hh := hstep c (t+4)
    change w (t+5) = w (t+4)+c (t+5) at hh
    linarith only [hh,hw1,hc1]
  have hw3 : w (t+3) = K-M-3*V := by
    have hh := hstep c (t+3)
    change w (t+4) = w (t+3)+c (t+4) at hh
    linarith only [hh,hw2,hc2]
  have hy1 : y (t+5) = H-K := by
    have hh := hstep w (t+5)
    change y (t+6) = y (t+5)+w (t+6) at hh
    linarith only [hh,hy0,hw0]
  have hy2 : y (t+4) = H-2*K+V+W := by
    have hh := hstep w (t+4)
    change y (t+5) = y (t+4)+w (t+5) at hh
    linarith only [hh,hy1,hw1]
  have hy3 : y (t+3) = H-3*K+3*V+2*W := by
    have hh := hstep w (t+3)
    change y (t+4) = y (t+3)+w (t+4) at hh
    linarith only [hh,hy2,hw2]
  have hy4 : y (t+2) = H-4*K+M+6*V+2*W := by
    have hh := hstep w (t+2)
    change y (t+3) = y (t+2)+w (t+3) at hh
    linarith only [hh,hy3,hw3]
  have hx1 : x (t+5) = -H+J := by
    have hh := hstep y (t+5)
    change x (t+6) = x (t+5)+y (t+6) at hh
    linarith only [hh,hx0,hy0]
  have hx2 : x (t+4) = -2*H+J+K := by
    have hh := hstep y (t+4)
    change x (t+5) = x (t+4)+y (t+5) at hh
    linarith only [hh,hx1,hy1]
  have hx3 : x (t+3) = -3*H+J+3*K-V-W := by
    have hh := hstep y (t+3)
    change x (t+4) = x (t+3)+y (t+4) at hh
    linarith only [hh,hx2,hy2]
  have hx4 : x (t+2) = -4*H+J+6*K-4*V-3*W := by
    have hh := hstep y (t+2)
    change x (t+3) = x (t+2)+y (t+3) at hh
    linarith only [hh,hx3,hy3]
  have hx5 : x (t+1) = -5*H+J+10*K-M-10*V-5*W := by
    have hh := hstep y (t+1)
    change x (t+2) = x (t+1)+y (t+2) at hh
    linarith only [hh,hx4,hy4]
  have hz1 : z (t+5) = -J+L := by
    have hh := hstep x (t+5)
    change z (t+6) = z (t+5)+x (t+6) at hh
    linarith only [hh,hz0,hx0]
  have hz2 : z (t+4) = H-2*J+L := by
    have hh := hstep x (t+4)
    change z (t+5) = z (t+4)+x (t+5) at hh
    linarith only [hh,hz1,hx1]
  have hz3 : z (t+3) = 3*H-3*J-K+L := by
    have hh := hstep x (t+3)
    change z (t+4) = z (t+3)+x (t+4) at hh
    linarith only [hh,hz2,hx2]
  have hz4 : z (t+2) = 6*H-4*J-4*K+L+V+W := by
    have hh := hstep x (t+2)
    change z (t+3) = z (t+2)+x (t+3) at hh
    linarith only [hh,hz3,hx3]
  have hz5 : z (t+1) = 10*H-5*J-10*K+L+5*V+4*W := by
    have hh := hstep x (t+1)
    change z (t+2) = z (t+1)+x (t+2) at hh
    linarith only [hh,hz4,hx4]
  have hz6 : z t = 15*H-6*J-20*K+L+M+15*V+9*W := by
    have hh := hstep x t
    change z (t+1) = z t+x (t+1) at hh
    linarith only [hh,hz5,hx5]
  have hbase (j : ℕ) (hj : j ≤ t+6) : pairBlockBase (t+6) z j = z j := by
    rw [pairBlockBase,ite_eq_left hj]
  have hbase_hi (j : ℕ) (hj : t+8 < j) : pairBlockBase (t+6) z j = 0 := by
    rw [pairBlockBase,ite_eq_right (show ¬j ≤ t+6 by omega),ite_eq_right (show j ≠ t+6+1 by omega),ite_eq_right (show j ≠ t+6+2 by omega)]
  have hlow : pairBlockEnvelope (t+6) 6 v (t+6) = 240*H-192*J-160*K+64*L+M+60*V+48*W := by
    change ((((((pairBlockBase (t+6) z t+pairBlockBase (t+6) z (t+1))+(pairBlockBase (t+6) z (t+1)+pairBlockBase (t+6) z (t+2)))+((pairBlockBase (t+6) z (t+1)+pairBlockBase (t+6) z (t+2))+(pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3))))+(((pairBlockBase (t+6) z (t+1)+pairBlockBase (t+6) z (t+2))+(pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3)))+((pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3))+(pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4)))))+((((pairBlockBase (t+6) z (t+1)+pairBlockBase (t+6) z (t+2))+(pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3)))+((pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3))+(pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4))))+(((pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3))+(pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4)))+((pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4))+(pairBlockBase (t+6) z (t+4)+pairBlockBase (t+6) z (t+5))))))+(((((pairBlockBase (t+6) z (t+1)+pairBlockBase (t+6) z (t+2))+(pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3)))+((pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3))+(pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4))))+(((pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3))+(pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4)))+((pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4))+(pairBlockBase (t+6) z (t+4)+pairBlockBase (t+6) z (t+5)))))+((((pairBlockBase (t+6) z (t+2)+pairBlockBase (t+6) z (t+3))+(pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4)))+((pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4))+(pairBlockBase (t+6) z (t+4)+pairBlockBase (t+6) z (t+5))))+(((pairBlockBase (t+6) z (t+3)+pairBlockBase (t+6) z (t+4))+(pairBlockBase (t+6) z (t+4)+pairBlockBase (t+6) z (t+5)))+((pairBlockBase (t+6) z (t+4)+pairBlockBase (t+6) z (t+5))+(pairBlockBase (t+6) z (t+5)+pairBlockBase (t+6) z (t+6))))))) = _
    rw [hbase (t+6) (by omega),hbase (t+5) (by omega),hbase (t+4) (by omega),hbase (t+3) (by omega),hbase (t+2) (by omega),hbase (t+1) (by omega),hbase t (by omega),hz0,hz1,hz2,hz3,hz4,hz5,hz6]
    ring
  have hz : pairBlockEnvelope (t+6) 6 v (t+15) = 0 := by
    change ((((((pairBlockBase (t+6) z (t+9)+pairBlockBase (t+6) z (t+10))+(pairBlockBase (t+6) z (t+10)+pairBlockBase (t+6) z (t+11)))+((pairBlockBase (t+6) z (t+10)+pairBlockBase (t+6) z (t+11))+(pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12))))+(((pairBlockBase (t+6) z (t+10)+pairBlockBase (t+6) z (t+11))+(pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12)))+((pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12))+(pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13)))))+((((pairBlockBase (t+6) z (t+10)+pairBlockBase (t+6) z (t+11))+(pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12)))+((pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12))+(pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13))))+(((pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12))+(pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13)))+((pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13))+(pairBlockBase (t+6) z (t+13)+pairBlockBase (t+6) z (t+14))))))+(((((pairBlockBase (t+6) z (t+10)+pairBlockBase (t+6) z (t+11))+(pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12)))+((pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12))+(pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13))))+(((pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12))+(pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13)))+((pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13))+(pairBlockBase (t+6) z (t+13)+pairBlockBase (t+6) z (t+14)))))+((((pairBlockBase (t+6) z (t+11)+pairBlockBase (t+6) z (t+12))+(pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13)))+((pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13))+(pairBlockBase (t+6) z (t+13)+pairBlockBase (t+6) z (t+14))))+(((pairBlockBase (t+6) z (t+12)+pairBlockBase (t+6) z (t+13))+(pairBlockBase (t+6) z (t+13)+pairBlockBase (t+6) z (t+14)))+((pairBlockBase (t+6) z (t+13)+pairBlockBase (t+6) z (t+14))+(pairBlockBase (t+6) z (t+14)+pairBlockBase (t+6) z (t+15))))))) = 0
    norm_num [hbase_hi (t+9) (by omega),hbase_hi (t+10) (by omega),hbase_hi (t+11) (by omega),hbase_hi (t+12) (by omega),hbase_hi (t+13) (by omega),hbase_hi (t+14) (by omega),hbase_hi (t+15) (by omega)]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := eight_pair_block_rows v (t+6) (by omega)
  change pairBlockEnvelope (t+6) 6 v (t+7) = -129*J+63*L+111*H+T-hornerMass v (t+6)+U-49*hornerSecondMoment v (t+6)-38*hornerMoment v (t+6) at h1
  rw [hM] at h1
  rw [hW] at h1
  rw [hV] at h1
  change pairBlockEnvelope (t+6) 6 v (t+8) = -72*J+57*L+39*H+6*T+7*U-10*hornerSecondMoment v (t+6)-9*hornerMoment v (t+6) at h2
  rw [hW] at h2
  rw [hV] at h2
  change pairBlockEnvelope (t+6) 6 v (t+9) = -30*J+42*L+9*H+15*T+21*U-hornerSecondMoment v (t+6)-hornerMoment v (t+6) at h3
  rw [hW] at h3
  rw [hV] at h3
  change pairBlockEnvelope (t+6) 6 v (t+10) = -8*J+22*L+H+20*T+35*U at h4
  change pairBlockEnvelope (t+6) 6 v (t+11) = -J+7*L+15*T+35*U at h5
  change pairBlockEnvelope (t+6) 6 v (t+12) = L+6*T+21*U at h6
  change pairBlockEnvelope (t+6) 6 v (t+13) = T+7*U at h7
  change pairBlockEnvelope (t+6) 6 v (t+14) = U at h8
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change pairBlockEnvelope (t+6) 6 v (t+6)+pairBlockEnvelope (t+6) 6 v (t+7) = _
    rw [hlow,h1]
    ring
  · change pairBlockEnvelope (t+6) 6 v (t+7)+pairBlockEnvelope (t+6) 6 v (t+8) = _
    rw [h1,h2]
    ring
  · change pairBlockEnvelope (t+6) 6 v (t+8)+pairBlockEnvelope (t+6) 6 v (t+9) = _
    rw [h2,h3]
    ring
  · change pairBlockEnvelope (t+6) 6 v (t+9)+pairBlockEnvelope (t+6) 6 v (t+10) = _
    rw [h3,h4]
    ring
  · change pairBlockEnvelope (t+6) 6 v (t+10)+pairBlockEnvelope (t+6) 6 v (t+11) = _
    rw [h4,h5]
    ring
  · change pairBlockEnvelope (t+6) 6 v (t+11)+pairBlockEnvelope (t+6) 6 v (t+12) = _
    rw [h5,h6]
    ring
  · change pairBlockEnvelope (t+6) 6 v (t+12)+pairBlockEnvelope (t+6) 6 v (t+13) = _
    rw [h6,h7]
    ring
  · change pairBlockEnvelope (t+6) 6 v (t+13)+pairBlockEnvelope (t+6) 6 v (t+14) = _
    rw [h7,h8]
    ring
  · change pairBlockEnvelope (t+6) 6 v (t+14)+pairBlockEnvelope (t+6) 6 v (t+15) = _
    rw [h8,hz]
    ring

def ninePairWeight (R : ℝ) (i : ℕ) : ℝ :=
  match i with
  | 1 => R^8/40320+R^7/1120+181*R^6/960+13*R^5/240+6109*R^4/1920-179*R^3/480+71867*R^2/10080-611*R/280+1
  | 2 => R^8/5040+R^7/144+187*R^6/720+1049*R^5/720+2171*R^4/360+821*R^3/72+1282*R^2/105+139*R/30
  | 3 => R^8/1440+17*R^7/720+323*R^6/720+1189*R^5/360+18649*R^4/1440+19613*R^3/720+143*R^2/5+343*R/30
  | 4 => R^8/720+11*R^7/240+491*R^6/720+1189*R^5/240+869*R^4/45+1223*R^3/30+7741*R^2/180+517*R/30
  | 5 => R^8/576+R^7/18+1073*R^6/1440+1853*R^5/360+11273*R^4/576+2935*R^3/72+30731*R^2/720+511*R/30
  | 6 => R^8/720+31*R^7/720+131*R^6/240+2599*R^5/720+533*R^4/40+9797*R^3/360+5063*R^2/180+167*R/15
  | 7 => R^8/1440+R^7/48+61*R^6/240+13*R^5/8+2803*R^4/480+187*R^3/16+2143*R^2/180+14*R/3
  | 8 => R^8/5040+29*R^7/5040+49*R^6/720+61*R^5/144+67*R^4/45+527*R^3/180+103*R^2/35+8*R/7
  | 9 => R^8/40320+R^7/1440+23*R^6/2880+7*R^5/144+967*R^4/5760+469*R^3/1440+363*R^2/1120+R/8
  | _ => 0

set_option maxHeartbeats 6000000 in
theorem nine_pair_block_sum (b : ℕ → ℝ) (p : ℕ) (hp : 6 ≤ p) (hb : b 0 = 0)
    (i : ℕ) (hi : 0 < i) (hi' : i ≤ 9) :
    pairBlockEnvelope p 7 b (p+i) = ∑ j ∈ Finset.range p, ninePairWeight ((p : ℝ)+1-((j+1 : ℕ) : ℝ)) i * b (j+1) := by
  let M := hornerMass b p
  let W := hornerMoment b p
  let V := hornerSecondMoment b p
  let K := hornerMoment (jetPrefix (jetPrefix b)) p
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
  let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) p
  let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) p
  let U := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) p
  obtain ⟨hM,hW⟩ := horner_majorants_sum b p
  have hV := horner_second_moment_sum b p
  have hK := double_prefix_horner_moment b p
  have hH := triple_prefix_horner_moment b p
  have hJ := quadruple_prefix_horner_moment b p
  have hL := quintuple_prefix_horner_moment b p
  have hT := sextuple_prefix_horner_moment b p
  have hU := septuple_prefix_horner_moment b p
  rw [Finset.sum_range_succ'] at hM hW hV hK hH hJ hL hT hU
  simp only [hb,mul_zero,add_zero] at hM hW hV hK hH hJ hL hT hU
  have hlin (u t z a e c d f g : ℝ) : u*U+t*T+z*L+a*J+e*H+c*K+d*V+f*W+g*M =
      ∑ j ∈ Finset.range p, (u*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))*((p : ℝ)+8-((j+1 : ℕ) : ℝ))/40320))+t*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))/5040))+z*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))/720))+a*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))/120))+e*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))/24))+c*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))/6))+d*((((p : ℝ)-((j+1 : ℕ) : ℝ))*((p : ℝ)+1-((j+1 : ℕ) : ℝ))/2))+f*(((p : ℝ)+1-((j+1 : ℕ) : ℝ)))+g*(1))*b (j+1) := by
    dsimp only [U,T,L,J,H,K,V,W,M]
    rw [hU,hT,hL,hJ,hH,hK,hV,hW,hM,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := nine_pair_block_rows b p hp
  interval_cases i
  · change pairBlockEnvelope p 7 b (p+1) = 351*H-321*J-209*K+127*L+M+T+U+71*V+58*W at h1
    rw [h1,show 351*H-321*J-209*K+127*L+M+T+U+71*V+58*W = (1)*U+(1)*T+(127)*L+(-321)*J+(351)*H+(-209)*K+(71)*V+(58)*W+(1)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ninePairWeight]
    ring
  · change pairBlockEnvelope p 7 b (p+2) = 150*H-201*J-59*K+120*L+7*T+8*U+12*V+11*W at h2
    rw [h2,show 150*H-201*J-59*K+120*L+7*T+8*U+12*V+11*W = (8)*U+(7)*T+(120)*L+(-201)*J+(150)*H+(-59)*K+(12)*V+(11)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ninePairWeight]
    ring
  · change pairBlockEnvelope p 7 b (p+3) = 48*H-102*J-11*K+99*L+21*T+28*U+V+W at h3
    rw [h3,show 48*H-102*J-11*K+99*L+21*T+28*U+V+W = (28)*U+(21)*T+(99)*L+(-102)*J+(48)*H+(-11)*K+(1)*V+(1)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ninePairWeight]
    ring
  · change pairBlockEnvelope p 7 b (p+4) = 10*H-38*J-K+64*L+35*T+56*U at h4
    rw [h4,show 10*H-38*J-K+64*L+35*T+56*U = (56)*U+(35)*T+(64)*L+(-38)*J+(10)*H+(-1)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ninePairWeight]
    ring
  · change pairBlockEnvelope p 7 b (p+5) = H-9*J+29*L+35*T+70*U at h5
    rw [h5,show H-9*J+29*L+35*T+70*U = (70)*U+(35)*T+(29)*L+(-9)*J+(1)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ninePairWeight]
    ring
  · change pairBlockEnvelope p 7 b (p+6) = -J+8*L+21*T+56*U at h6
    rw [h6,show -J+8*L+21*T+56*U = (56)*U+(21)*T+(8)*L+(-1)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ninePairWeight]
    ring
  · change pairBlockEnvelope p 7 b (p+7) = L+7*T+28*U at h7
    rw [h7,show L+7*T+28*U = (28)*U+(7)*T+(1)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ninePairWeight]
    ring
  · change pairBlockEnvelope p 7 b (p+8) = T+8*U at h8
    rw [h8,show T+8*U = (8)*U+(1)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ninePairWeight]
    ring
  · change pairBlockEnvelope p 7 b (p+9) = U at h9
    rw [h9,show U = (1)*U+(0)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ninePairWeight]
    ring

theorem choose_nine_real (n : ℕ) (hn : 9 ≤ n) :
    362880*(n.choose 9 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3)*((n : ℝ)-4)*((n : ℝ)-5)*((n : ℝ)-6)*((n : ℝ)-7)*((n : ℝ)-8) := by
  have hs : (n.choose 9 : ℝ)*9 = (n.choose 8 : ℝ)*((n : ℝ)-8) := by
    have he : (n.choose 9 : ℝ)*((8+1 : ℕ) : ℝ) = (n.choose 8 : ℝ)*((n-8 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n 8
    rw [Nat.cast_sub (by omega : 8 ≤ n)] at he
    norm_num at he
    exact he
  have h8 := choose_eight_real n (by omega)
  have hh := congrArg (fun a : ℝ => a*((n : ℝ)-8)) h8
  nlinarith only [hs,hh]

set_option maxHeartbeats 8000000 in
theorem d_first_ge_nine_pair_weight (p k r : ℕ) (hp : 15 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) :
    ninePairWeight (r : ℝ) 1 ≤ D p k (p+1) := by
  let R : ℝ := r
  have hr1 : 1 ≤ r := by omega
  have hR : 0 < R := by dsimp only [R]; exact_mod_cast (show 0 < r by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrel := d_first_choose_previous p k r hk hkp hr
  change R*D p k (p+1) = _ at hrel
  change ninePairWeight R 1 ≤ D p k (p+1)
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [hrel]
  by_cases hsmall : r ≤ 14
  · have hC : ((31 : ℕ).choose (r-1) : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (r-1) (show 31 ≤ 2*p+1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    have hkmin : (16 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 16 ≤ r+k by omega)
    dsimp only [R]
    interval_cases r <;> norm_num [ninePairWeight,Nat.choose] at hmul hkmin ⊢ <;> linarith only [hmul,hkmin]
  have hR15 : (15 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast (show 15 ≤ r by omega)
  have hc : ∀ j : ℕ, 9 ≤ j → j ≤ p → (2*p+1).choose 9 ≤ (2*p+1).choose j := by
    intro j hj hjp
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j+1 = 9
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hC : ((2*r+1).choose 9 : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose 9 (show 2*r+1 ≤ 2*p+1 by omega)).trans (hc (r-1) (by omega) (by omega))
  have hmul := mul_le_mul hk' hC (by positivity : 0 ≤ ((2*r+1).choose 9 : ℝ)) (by positivity : 0 ≤ (k : ℝ))
  have hpoly := choose_nine_real (2*r+1) (by omega)
  push_cast at hpoly
  change 362880*((2*r+1).choose 9 : ℝ) = (2*R+1)*(2*R+1-1)*(2*R+1-2)*(2*R+1-3)*(2*R+1-4)*(2*R+1-5)*(2*R+1-6)*(2*R+1-7)*(2*R+1-8) at hpoly
  have hdiff : 0 ≤ 662774918400+3357484360560*(R-15)^1+1637118091260*(R-15)^2+364260101744*(R-15)^3+46950642333*(R-15)^4+3811320975*(R-15)^5+199109610*(R-15)^6+6530586*(R-15)^7+122877*(R-15)^8+1015*(R-15)^9 := by
    have ht : 0 ≤ R-15 := sub_nonneg.mpr hR15
    positivity
  change R*(R^8/40320+R^7/1120+181*R^6/960+13*R^5/240+6109*R^4/1920-179*R^3/480+71867*R^2/10080-611*R/280+1) ≤ _
  have hgap : R*(R^8/40320+R^7/1120+181*R^6/960+13*R^5/240+6109*R^4/1920-179*R^3/480+71867*R^2/10080-611*R/280+1) ≤
      2*((2*r+1).choose 9 : ℝ) := by
    nlinarith only [hpoly,hdiff]
  exact hgap.trans (by linarith only [hmul])

theorem d_second_ge_15_first (p k : ℕ) (hp : 15 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    15*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (15 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hpos : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : 15*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ 2*(p : ℝ)-13 by linarith only [hp']),
      mul_nonneg (show 0 ≤ 2*(p : ℝ)-29 by linarith only [hp']) (show 0 ≤ 2*(p : ℝ)+2 by positivity)]
  have he := d_target_step_identity p k (p+1) hk hkp (by omega)
  push_cast at he
  have hh := mul_le_mul_of_nonneg_right hratio (d_nonneg p k (p+1) hkp (by omega))
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [he,hh,ht]

theorem d_second_ge_70_first (p k : ℕ) (hp : 70 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    70*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (70 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hpos : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : 70*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ 2*(p : ℝ)-68 by linarith only [hp']),
      mul_nonneg (show 0 ≤ 2*(p : ℝ)-139 by linarith only [hp']) (show 0 ≤ 2*(p : ℝ)+2 by positivity)]
  have he := d_target_step_identity p k (p+1) hk hkp (by omega)
  push_cast at he
  have hh := mul_le_mul_of_nonneg_right hratio (d_nonneg p k (p+1) hkp (by omega))
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [he,hh,ht]

set_option maxHeartbeats 6000000 in
theorem nine_pair_weight_le_15_first_bounded (R : ℝ) (hR : 1 ≤ R) (hR' : R ≤ 19) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 9) :
    ninePairWeight R i ≤ 15*ninePairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hy : 0 ≤ 19-R := sub_nonneg.mpr hR'
  interval_cases i
  · have h : 0 ≤ 3991680+11295024*(R-1)^1+13150116*(R-1)^2+7860244*(R-1)^3+3114223*(R-1)^4+601216*(R-1)^5+105574*(R-1)^6+316*(R-1)^7+7*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 2056320+6244656*(R-1)^1+8026276*(R-1)^2+5184396*(R-1)^3+2323923*(R-1)^4+465864*(R-1)^5+79194*(R-1)^6+13*(19-R)*(R-1)^7+750*(19-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 362880+1791312*(R-1)^1+3444020*(R-1)^2+2726276*(R-1)^3+1560111*(R-1)^4+322448*(R-1)^5+33498*(R-1)^6+41*(19-R)*(R-1)^7+2374*(19-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 362880+1726800*(R-1)^1+3269804*(R-1)^2+2541140*(R-1)^3+1457785*(R-1)^4+290360*(R-1)^5+14206*(R-1)^6+55*(19-R)*(R-1)^7+3130*(19-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 2056320+6146544*(R-1)^1+7758148*(R-1)^2+4893924*(R-1)^3+2158751*(R-1)^4+411936*(R-1)^5+41786*(R-1)^6+41*(19-R)*(R-1)^7+2262*(19-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 3991680+11277936*(R-1)^1+13097412*(R-1)^2+7795564*(R-1)^3+3070403*(R-1)^4+582904*(R-1)^5+89834*(R-1)^6+13*(19-R)*(R-1)^7+638*(19-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 5080320+14195664*(R-1)^1+16181172*(R-1)^2+9507316*(R-1)^3+3623263*(R-1)^4+690256*(R-1)^5+113638*(R-1)^6+364*(R-1)^7+7*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 5402880+15067296*(R-1)^1+17113096*(R-1)^2+10032456*(R-1)^3+3796086*(R-1)^4+724584*(R-1)^5+117684*(R-1)^6+624*(R-1)^7+14*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]

set_option maxHeartbeats 6000000 in
theorem nine_pair_weight_le_20_first_bounded (R : ℝ) (hR : 1 ≤ R) (hR' : R ≤ 34) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 9) :
    ninePairWeight R i ≤ 20*ninePairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hy : 0 ≤ 34-R := sub_nonneg.mpr hR'
  interval_cases i
  · have h : 0 ≤ 5806080+16353984*(R-1)^1+18893856*(R-1)^2+11226824*(R-1)^3+4387068*(R-1)^4+844256*(R-1)^5+144984*(R-1)^6+536*(R-1)^7+12*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 3870720+11303616*(R-1)^1+13770016*(R-1)^2+8550976*(R-1)^3+3596768*(R-1)^4+708904*(R-1)^5+113624*(R-1)^6+8*(34-R)*(R-1)^7+560*(34-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 2177280+6850272*(R-1)^1+9187760*(R-1)^2+6092856*(R-1)^3+2832956*(R-1)^4+565488*(R-1)^5+29708*(R-1)^6+36*(34-R)*(R-1)^7+2604*(34-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 2177280+6785760*(R-1)^1+9013544*(R-1)^2+5907720*(R-1)^3+2730630*(R-1)^4+274218*(R-1)^5+50*(34-R)*(R-1)^7+3570*(34-R)*(R-1)^6+7854*(34-R)*(R-1)^5 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 3870720+11205504*(R-1)^1+13501888*(R-1)^2+8260504*(R-1)^3+3431596*(R-1)^4+654976*(R-1)^5+39676*(R-1)^6+36*(34-R)*(R-1)^7+2492*(34-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 5806080+16336896*(R-1)^1+18841152*(R-1)^2+11162144*(R-1)^3+4343248*(R-1)^4+825944*(R-1)^5+125944*(R-1)^6+8*(34-R)*(R-1)^7+448*(34-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 6894720+19254624*(R-1)^1+21924912*(R-1)^2+12873896*(R-1)^3+4896108*(R-1)^4+933296*(R-1)^5+153048*(R-1)^6+584*(R-1)^7+12*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 7217280+20126256*(R-1)^1+22856836*(R-1)^2+13399036*(R-1)^3+5068931*(R-1)^4+967624*(R-1)^5+157094*(R-1)^6+844*(R-1)^7+19*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]

set_option maxHeartbeats 6000000 in
theorem nine_pair_weight_le_35_first_bounded (R : ℝ) (hR : 1 ≤ R) (hR' : R ≤ 69) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 9) :
    ninePairWeight R i ≤ 35*ninePairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hy : 0 ≤ 69-R := sub_nonneg.mpr hR'
  interval_cases i
  · have h : 0 ≤ 11249280+31530864*(R-1)^1+36125076*(R-1)^2+21326564*(R-1)^3+8205603*(R-1)^4+1573376*(R-1)^5+263214*(R-1)^6+1196*(R-1)^7+27*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 9313920+26480496*(R-1)^1+31001236*(R-1)^2+18650716*(R-1)^3+7415303*(R-1)^4+1438024*(R-1)^5+250334*(R-1)^6+364*(R-1)^7+7*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 7620480+22027152*(R-1)^1+26418980*(R-1)^2+16192596*(R-1)^3+6651491*(R-1)^4+1294608*(R-1)^5+85358*(R-1)^6+21*(69-R)*(R-1)^7+2184*(69-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 7620480+21962640*(R-1)^1+26244764*(R-1)^2+16007460*(R-1)^3+3000109*(R-1)^4+35*(69-R)*(R-1)^7+3640*(69-R)*(R-1)^6+19334*(69-R)*(R-1)^5+52192*(69-R)*(R-1)^4 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 9313920+26382384*(R-1)^1+30733108*(R-1)^2+18360244*(R-1)^3+7250131*(R-1)^4+1384096*(R-1)^5+99246*(R-1)^6+21*(69-R)*(R-1)^7+2072*(69-R)*(R-1)^6 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 11249280+31513776*(R-1)^1+36072372*(R-1)^2+21261884*(R-1)^3+8161783*(R-1)^4+1555064*(R-1)^5+258958*(R-1)^6+476*(R-1)^7+7*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 12337920+34431504*(R-1)^1+39156132*(R-1)^2+22973636*(R-1)^3+8714643*(R-1)^4+1662416*(R-1)^5+271278*(R-1)^6+1244*(R-1)^7+27*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 12660480+35303136*(R-1)^1+40088056*(R-1)^2+23498776*(R-1)^3+8887466*(R-1)^4+1696744*(R-1)^5+275324*(R-1)^6+1504*(R-1)^7+34*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]

set_option maxHeartbeats 6000000 in
theorem nine_pair_weight_le_70_first (R : ℝ) (hR : 1 ≤ R) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 9) :
    ninePairWeight R i ≤ 70*ninePairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  interval_cases i
  · have h : 0 ≤ 23950080+66943584*(R-1)^1+76331256*(R-1)^2+44892624*(R-1)^3+17115518*(R-1)^4+3274656*(R-1)^5+539084*(R-1)^6+2736*(R-1)^7+62*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 22014720+61893216*(R-1)^1+71207416*(R-1)^2+42216776*(R-1)^3+16325218*(R-1)^4+3139304*(R-1)^5+526204*(R-1)^6+1904*(R-1)^7+42*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 20321280+57439872*(R-1)^1+66625160*(R-1)^2+39758656*(R-1)^3+15561406*(R-1)^4+2995888*(R-1)^5+509740*(R-1)^6+784*(R-1)^7+14*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 20321280+57375360*(R-1)^1+66450944*(R-1)^2+39573520*(R-1)^3+15459080*(R-1)^4+2963800*(R-1)^5+504056*(R-1)^6+280*(R-1)^7 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 22014720+61795104*(R-1)^1+70939288*(R-1)^2+41926304*(R-1)^3+16160046*(R-1)^4+3085376*(R-1)^5+516012*(R-1)^6+896*(R-1)^7+14*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 23950080+66926496*(R-1)^1+76278552*(R-1)^2+44827944*(R-1)^3+17071698*(R-1)^4+3256344*(R-1)^5+534828*(R-1)^6+2016*(R-1)^7+42*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 25038720+69844224*(R-1)^1+79362312*(R-1)^2+46539696*(R-1)^3+17624558*(R-1)^4+3363696*(R-1)^5+547148*(R-1)^6+2784*(R-1)^7+62*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 25361280+70715856*(R-1)^1+80294236*(R-1)^2+47064836*(R-1)^3+17797381*(R-1)^4+3398024*(R-1)^5+551194*(R-1)^6+3044*(R-1)^7+69*(R-1)^8 := by positivity
    norm_num [ninePairWeight]
    nlinarith only [h]

theorem nine_pair_weight_rows_large (p k i : ℕ) (hp : 15 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 9) :
    ninePairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  have hcast : ((p+1-k : ℕ) : ℝ) = (p : ℝ)+1-k := by
    rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
  have h1 := d_first_ge_nine_pair_weight p k (p+1-k) hp hk hkp (by omega)
  rw [hcast] at h1
  by_cases h : i = 1
  · subst i
    exact h1
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : 1 ≤ (p : ℝ)+1-k := by linarith only [hkp']
  have h4 := d_target_mono p k (p+2) (p+i) hk hkp (by omega) (by omega)
  by_cases h70 : 70 ≤ p
  · have h2 := nine_pair_weight_le_70_first ((p : ℝ)+1-k) hR i (by omega) hi'
    have h3 := d_second_ge_70_first p k h70 hk hkp
    linarith only [h1,h2,h3,h4]
  by_cases h35 : 35 ≤ p
  · have hp' : (p : ℝ) ≤ 69 := by exact_mod_cast (show p ≤ 69 by omega)
    have h2 := nine_pair_weight_le_35_first_bounded ((p : ℝ)+1-k) hR (by linarith only [hp',hk']) i (by omega) hi'
    have h3 := d_second_ge_35_first p k h35 hk hkp
    linarith only [h1,h2,h3,h4]
  by_cases h20 : 20 ≤ p
  · have hp' : (p : ℝ) ≤ 34 := by exact_mod_cast (show p ≤ 34 by omega)
    have h2 := nine_pair_weight_le_20_first_bounded ((p : ℝ)+1-k) hR (by linarith only [hp',hk']) i (by omega) hi'
    have h3 := d_second_ge_twenty_first p k h20 hk hkp
    linarith only [h1,h2,h3,h4]
  have hp' : (p : ℝ) ≤ 19 := by exact_mod_cast (show p ≤ 19 by omega)
  have h2 := nine_pair_weight_le_15_first_bounded ((p : ℝ)+1-k) hR (by linarith only [hp',hk']) i (by omega) hi'
  have h3 := d_second_ge_15_first p k hp hk hkp
  linarith only [h1,h2,h3,h4]

set_option maxHeartbeats 8000000 in
theorem nine_pair_weight_rows_uniform (p k i : ℕ) (hp : 12 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 9) :
    ninePairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 15 ≤ p
  · exact nine_pair_weight_rows_large p k i h hk hkp hi hi'
  have hp' : p ≤ 14 := by omega
  interval_cases p <;> interval_cases k <;> interval_cases i <;> norm_num [ninePairWeight,D,Nat.factorial]

theorem polynomial_degree_le_p_add_nine_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 12 ≤ p)
    (hd : P.natDegree ≤ p+9) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+8
  · exact polynomial_degree_le_p_add_eight_goodman P p (by omega) hsmall h0 hv n hn
  by_cases hnd : n ≤ p+9
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 7 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 7 b n at h
    have he : p+(n-p) = n := by omega
    have hs := nine_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := nine_pair_weight_rows_uniform p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

theorem polynomial_counterexample_degree_ten_lower (P : Polynomial ℂ) (p n : ℕ) (hp : 12 ≤ p)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+10 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_nine_goodman P p hp (by omega) h0 hv n hn)) hbad

end Goodman
end
end
