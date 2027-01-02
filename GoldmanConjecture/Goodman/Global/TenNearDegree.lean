module

public import Goodman.Global.NineNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem octuple_prefix_horner_moment (b : ℕ → ℝ) (p : ℕ) :
    hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))))) p = ∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)*((p : ℝ)+7-j)*((p : ℝ)+8-j)*((p : ℝ)+9-j)/362880)*b j := by
  induction p with
  | zero => norm_num [hornerMoment,jetPrefix]
  | succ p ih =>
    have hM : hornerMass (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))))) (p+1) =
        hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) (p+1) :=
      (prefix_horner_moments (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) (p+1)).1
    rw [hornerMoment,ih,hM,septuple_prefix_horner_moment,
      Finset.sum_range_succ (f := fun j : ℕ => (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)/40320)*b j) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)*((((p+1 : ℕ) : ℝ))+9-j)/362880)*b j) (n := p+1)]
    have he : (∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)*((p : ℝ)+7-j)*((p : ℝ)+8-j)*((p : ℝ)+9-j)/362880)*b j) +
        (∑ j ∈ Finset.range (p+1), (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)/40320)*b j) =
        ∑ j ∈ Finset.range (p+1), (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)*((((p+1 : ℕ) : ℝ))+9-j)/362880)*b j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    push_cast at he ⊢
    linarith only [he]

set_option maxHeartbeats 12000000 in
theorem ten_pair_block_rows (b : ℕ → ℝ) (p : ℕ) (hp : 7 ≤ p) :
    let M := hornerMass b p
    let W := hornerMoment b p
    let V := hornerSecondMoment b p
    let K := hornerMoment (jetPrefix (jetPrefix b)) p
    let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
    let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
    let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) p
    let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) p
    let U := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) p
    let B := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))))) p
    pairBlockEnvelope p 8 b (p+1) = B-769*H+1023*J+351*K-769*L-M+255*T+U-97*V-82*W ∧
    pairBlockEnvelope p 8 b (p+2) = 9*B-268*H+501*J+83*K-522*L+247*T+8*U-14*V-13*W ∧
    pairBlockEnvelope p 8 b (p+3) = 36*B-70*H+198*J+13*K-303*L+219*T+28*U-V-W ∧
    pairBlockEnvelope p 8 b (p+4) = 84*B-12*H+58*J+K-140*L+163*T+56*U ∧
    pairBlockEnvelope p 8 b (p+5) = 126*B-H+11*J-47*L+93*T+70*U ∧
    pairBlockEnvelope p 8 b (p+6) = 126*B+J-10*L+37*T+56*U ∧
    pairBlockEnvelope p 8 b (p+7) = 84*B-L+9*T+28*U ∧
    pairBlockEnvelope p 8 b (p+8) = 36*B+T+8*U ∧
    pairBlockEnvelope p 8 b (p+9) = 9*B+U ∧
    pairBlockEnvelope p 8 b (p+10) = B := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, p = t+7 := ⟨p-7,by omega⟩
  subst p
  let v := jetPrefix b
  let a := jetPrefix v
  let c := jetPrefix a
  let w := jetPrefix c
  let y := jetPrefix w
  let x := jetPrefix y
  let z := jetPrefix x
  let q := jetPrefix z
  let M := hornerMass b (t+7)
  let W := hornerMoment b (t+7)
  let V := hornerSecondMoment b (t+7)
  let K := hornerMoment (jetPrefix (jetPrefix b)) (t+7)
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) (t+7)
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) (t+7)
  let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) (t+7)
  let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) (t+7)
  let U := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) (t+7)
  let B := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))))) (t+7)
  have hM : hornerMass v (t+7) = W := (prefix_horner_moments b (t+7)).1
  have hW : hornerMoment v (t+7) = V+W := (prefix_horner_moments b (t+7)).2
  have hV : hornerSecondMoment v (t+7) = K-V-W := by
    have hh := (prefix_horner_moments v (t+7)).2
    change K = hornerSecondMoment v (t+7)+hornerMoment v (t+7) at hh
    linarith only [hh,hW]
  have hstep (d : ℕ → ℝ) (j : ℕ) : jetPrefix d (j+1) = jetPrefix d j+d (j+1) := by
    simpa only [jetPrefix_eq_mass] using (show hornerMass d (j+1) = hornerMass d j+d (j+1) from rfl)
  have hv0 : v (t+7) = M := jetPrefix_eq_mass b (t+7)
  have ha0 : a (t+7) = W := by
    change jetPrefix v (t+7) = W
    rw [jetPrefix_eq_mass,hM]
  have hc0 : c (t+7) = V+W := by
    change jetPrefix (jetPrefix v) (t+7) = V+W
    rw [jetPrefix_eq_mass,(prefix_horner_moments v (t+7)).1,hW]
  have hw0 : w (t+7) = K := by
    change jetPrefix c (t+7) = K
    exact (jetPrefix_eq_mass c (t+7)).trans ((prefix_horner_moments a (t+7)).1)
  have hy0 : y (t+7) = H := by
    change jetPrefix w (t+7) = H
    exact (jetPrefix_eq_mass w (t+7)).trans ((prefix_horner_moments c (t+7)).1)
  have hx0 : x (t+7) = J := by
    change jetPrefix y (t+7) = J
    exact (jetPrefix_eq_mass y (t+7)).trans ((prefix_horner_moments w (t+7)).1)
  have hz0 : z (t+7) = L := by
    change jetPrefix x (t+7) = L
    exact (jetPrefix_eq_mass x (t+7)).trans ((prefix_horner_moments y (t+7)).1)
  have hq0 : q (t+7) = T := by
    change jetPrefix z (t+7) = T
    exact (jetPrefix_eq_mass z (t+7)).trans ((prefix_horner_moments x (t+7)).1)
  have ha1 : a (t+6) = -M+W := by
    have hh := hstep v (t+6)
    change a (t+7) = a (t+6)+v (t+7) at hh
    linarith only [hh,ha0,hv0]
  have hc1 : c (t+6) = V := by
    have hh := hstep a (t+6)
    change c (t+7) = c (t+6)+a (t+7) at hh
    linarith only [hh,hc0,ha0]
  have hc2 : c (t+5) = M+V-W := by
    have hh := hstep a (t+5)
    change c (t+6) = c (t+5)+a (t+6) at hh
    linarith only [hh,hc1,ha1]
  have hw1 : w (t+6) = K-V-W := by
    have hh := hstep c (t+6)
    change w (t+7) = w (t+6)+c (t+7) at hh
    linarith only [hh,hw0,hc0]
  have hw2 : w (t+5) = K-2*V-W := by
    have hh := hstep c (t+5)
    change w (t+6) = w (t+5)+c (t+6) at hh
    linarith only [hh,hw1,hc1]
  have hw3 : w (t+4) = K-M-3*V := by
    have hh := hstep c (t+4)
    change w (t+5) = w (t+4)+c (t+5) at hh
    linarith only [hh,hw2,hc2]
  have hy1 : y (t+6) = H-K := by
    have hh := hstep w (t+6)
    change y (t+7) = y (t+6)+w (t+7) at hh
    linarith only [hh,hy0,hw0]
  have hy2 : y (t+5) = H-2*K+V+W := by
    have hh := hstep w (t+5)
    change y (t+6) = y (t+5)+w (t+6) at hh
    linarith only [hh,hy1,hw1]
  have hy3 : y (t+4) = H-3*K+3*V+2*W := by
    have hh := hstep w (t+4)
    change y (t+5) = y (t+4)+w (t+5) at hh
    linarith only [hh,hy2,hw2]
  have hy4 : y (t+3) = H-4*K+M+6*V+2*W := by
    have hh := hstep w (t+3)
    change y (t+4) = y (t+3)+w (t+4) at hh
    linarith only [hh,hy3,hw3]
  have hx1 : x (t+6) = -H+J := by
    have hh := hstep y (t+6)
    change x (t+7) = x (t+6)+y (t+7) at hh
    linarith only [hh,hx0,hy0]
  have hx2 : x (t+5) = -2*H+J+K := by
    have hh := hstep y (t+5)
    change x (t+6) = x (t+5)+y (t+6) at hh
    linarith only [hh,hx1,hy1]
  have hx3 : x (t+4) = -3*H+J+3*K-V-W := by
    have hh := hstep y (t+4)
    change x (t+5) = x (t+4)+y (t+5) at hh
    linarith only [hh,hx2,hy2]
  have hx4 : x (t+3) = -4*H+J+6*K-4*V-3*W := by
    have hh := hstep y (t+3)
    change x (t+4) = x (t+3)+y (t+4) at hh
    linarith only [hh,hx3,hy3]
  have hx5 : x (t+2) = -5*H+J+10*K-M-10*V-5*W := by
    have hh := hstep y (t+2)
    change x (t+3) = x (t+2)+y (t+3) at hh
    linarith only [hh,hx4,hy4]
  have hz1 : z (t+6) = -J+L := by
    have hh := hstep x (t+6)
    change z (t+7) = z (t+6)+x (t+7) at hh
    linarith only [hh,hz0,hx0]
  have hz2 : z (t+5) = H-2*J+L := by
    have hh := hstep x (t+5)
    change z (t+6) = z (t+5)+x (t+6) at hh
    linarith only [hh,hz1,hx1]
  have hz3 : z (t+4) = 3*H-3*J-K+L := by
    have hh := hstep x (t+4)
    change z (t+5) = z (t+4)+x (t+5) at hh
    linarith only [hh,hz2,hx2]
  have hz4 : z (t+3) = 6*H-4*J-4*K+L+V+W := by
    have hh := hstep x (t+3)
    change z (t+4) = z (t+3)+x (t+4) at hh
    linarith only [hh,hz3,hx3]
  have hz5 : z (t+2) = 10*H-5*J-10*K+L+5*V+4*W := by
    have hh := hstep x (t+2)
    change z (t+3) = z (t+2)+x (t+3) at hh
    linarith only [hh,hz4,hx4]
  have hz6 : z (t+1) = 15*H-6*J-20*K+L+M+15*V+9*W := by
    have hh := hstep x (t+1)
    change z (t+2) = z (t+1)+x (t+2) at hh
    linarith only [hh,hz5,hx5]
  have hq1 : q (t+6) = -L+T := by
    have hh := hstep z (t+6)
    change q (t+7) = q (t+6)+z (t+7) at hh
    linarith only [hh,hq0,hz0]
  have hq2 : q (t+5) = J-2*L+T := by
    have hh := hstep z (t+5)
    change q (t+6) = q (t+5)+z (t+6) at hh
    linarith only [hh,hq1,hz1]
  have hq3 : q (t+4) = -H+3*J-3*L+T := by
    have hh := hstep z (t+4)
    change q (t+5) = q (t+4)+z (t+5) at hh
    linarith only [hh,hq2,hz2]
  have hq4 : q (t+3) = -4*H+6*J+K-4*L+T := by
    have hh := hstep z (t+3)
    change q (t+4) = q (t+3)+z (t+4) at hh
    linarith only [hh,hq3,hz3]
  have hq5 : q (t+2) = -10*H+10*J+5*K-5*L+T-V-W := by
    have hh := hstep z (t+2)
    change q (t+3) = q (t+2)+z (t+3) at hh
    linarith only [hh,hq4,hz4]
  have hq6 : q (t+1) = -20*H+15*J+15*K-6*L+T-6*V-5*W := by
    have hh := hstep z (t+1)
    change q (t+2) = q (t+1)+z (t+2) at hh
    linarith only [hh,hq5,hz5]
  have hq7 : q t = -35*H+21*J+35*K-7*L-M+T-21*V-14*W := by
    have hh := hstep z t
    change q (t+1) = q t+z (t+1) at hh
    linarith only [hh,hq6,hz6]
  have hbase (j : ℕ) (hj : j ≤ t+7) : pairBlockBase (t+7) q j = q j := by
    rw [pairBlockBase,ite_eq_left hj]
  have hbase_hi (j : ℕ) (hj : t+9 < j) : pairBlockBase (t+7) q j = 0 := by
    rw [pairBlockBase,ite_eq_right (show ¬j ≤ t+7 by omega),ite_eq_right (show j ≠ t+7+1 by omega),ite_eq_right (show j ≠ t+7+2 by omega)]
  have hlow : pairBlockEnvelope (t+7) 7 v (t+7) = -560*H+672*J+280*K-448*L-M+128*T-84*V-70*W := by
    change (((((((pairBlockBase (t+7) q t+pairBlockBase (t+7) q (t+1))+(pairBlockBase (t+7) q (t+1)+pairBlockBase (t+7) q (t+2)))+((pairBlockBase (t+7) q (t+1)+pairBlockBase (t+7) q (t+2))+(pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))))+(((pairBlockBase (t+7) q (t+1)+pairBlockBase (t+7) q (t+2))+(pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3)))+((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4)))))+((((pairBlockBase (t+7) q (t+1)+pairBlockBase (t+7) q (t+2))+(pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3)))+((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))))+(((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4)))+((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5))))))+(((((pairBlockBase (t+7) q (t+1)+pairBlockBase (t+7) q (t+2))+(pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3)))+((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))))+(((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4)))+((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5)))))+((((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4)))+((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5))))+(((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5)))+((pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5))+(pairBlockBase (t+7) q (t+5)+pairBlockBase (t+7) q (t+6)))))))+((((((pairBlockBase (t+7) q (t+1)+pairBlockBase (t+7) q (t+2))+(pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3)))+((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))))+(((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4)))+((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5)))))+((((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4)))+((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5))))+(((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5)))+((pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5))+(pairBlockBase (t+7) q (t+5)+pairBlockBase (t+7) q (t+6))))))+(((((pairBlockBase (t+7) q (t+2)+pairBlockBase (t+7) q (t+3))+(pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4)))+((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5))))+(((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5)))+((pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5))+(pairBlockBase (t+7) q (t+5)+pairBlockBase (t+7) q (t+6)))))+((((pairBlockBase (t+7) q (t+3)+pairBlockBase (t+7) q (t+4))+(pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5)))+((pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5))+(pairBlockBase (t+7) q (t+5)+pairBlockBase (t+7) q (t+6))))+(((pairBlockBase (t+7) q (t+4)+pairBlockBase (t+7) q (t+5))+(pairBlockBase (t+7) q (t+5)+pairBlockBase (t+7) q (t+6)))+((pairBlockBase (t+7) q (t+5)+pairBlockBase (t+7) q (t+6))+(pairBlockBase (t+7) q (t+6)+pairBlockBase (t+7) q (t+7)))))))) = _
    rw [hbase (t+7) (by omega),hbase (t+6) (by omega),hbase (t+5) (by omega),hbase (t+4) (by omega),hbase (t+3) (by omega),hbase (t+2) (by omega),hbase (t+1) (by omega),hbase t (by omega),hq0,hq1,hq2,hq3,hq4,hq5,hq6,hq7]
    ring
  have hz : pairBlockEnvelope (t+7) 7 v (t+17) = 0 := by
    change (((((((pairBlockBase (t+7) q (t+10)+pairBlockBase (t+7) q (t+11))+(pairBlockBase (t+7) q (t+11)+pairBlockBase (t+7) q (t+12)))+((pairBlockBase (t+7) q (t+11)+pairBlockBase (t+7) q (t+12))+(pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))))+(((pairBlockBase (t+7) q (t+11)+pairBlockBase (t+7) q (t+12))+(pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13)))+((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14)))))+((((pairBlockBase (t+7) q (t+11)+pairBlockBase (t+7) q (t+12))+(pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13)))+((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))))+(((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14)))+((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15))))))+(((((pairBlockBase (t+7) q (t+11)+pairBlockBase (t+7) q (t+12))+(pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13)))+((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))))+(((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14)))+((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15)))))+((((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14)))+((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15))))+(((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15)))+((pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15))+(pairBlockBase (t+7) q (t+15)+pairBlockBase (t+7) q (t+16)))))))+((((((pairBlockBase (t+7) q (t+11)+pairBlockBase (t+7) q (t+12))+(pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13)))+((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))))+(((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14)))+((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15)))))+((((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14)))+((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15))))+(((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15)))+((pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15))+(pairBlockBase (t+7) q (t+15)+pairBlockBase (t+7) q (t+16))))))+(((((pairBlockBase (t+7) q (t+12)+pairBlockBase (t+7) q (t+13))+(pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14)))+((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15))))+(((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15)))+((pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15))+(pairBlockBase (t+7) q (t+15)+pairBlockBase (t+7) q (t+16)))))+((((pairBlockBase (t+7) q (t+13)+pairBlockBase (t+7) q (t+14))+(pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15)))+((pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15))+(pairBlockBase (t+7) q (t+15)+pairBlockBase (t+7) q (t+16))))+(((pairBlockBase (t+7) q (t+14)+pairBlockBase (t+7) q (t+15))+(pairBlockBase (t+7) q (t+15)+pairBlockBase (t+7) q (t+16)))+((pairBlockBase (t+7) q (t+15)+pairBlockBase (t+7) q (t+16))+(pairBlockBase (t+7) q (t+16)+pairBlockBase (t+7) q (t+17)))))))) = 0
    norm_num [hbase_hi (t+10) (by omega),hbase_hi (t+11) (by omega),hbase_hi (t+12) (by omega),hbase_hi (t+13) (by omega),hbase_hi (t+14) (by omega),hbase_hi (t+15) (by omega),hbase_hi (t+16) (by omega),hbase_hi (t+17) (by omega)]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := nine_pair_block_rows v (t+7) (by omega)
  change pairBlockEnvelope (t+7) 7 v (t+8) = 351*J-321*L-209*H+127*T+hornerMass v (t+7)+U+B+71*hornerSecondMoment v (t+7)+58*hornerMoment v (t+7) at h1
  rw [hM] at h1
  rw [hW] at h1
  rw [hV] at h1
  change pairBlockEnvelope (t+7) 7 v (t+9) = 150*J-201*L-59*H+120*T+7*U+8*B+12*hornerSecondMoment v (t+7)+11*hornerMoment v (t+7) at h2
  rw [hW] at h2
  rw [hV] at h2
  change pairBlockEnvelope (t+7) 7 v (t+10) = 48*J-102*L-11*H+99*T+21*U+28*B+hornerSecondMoment v (t+7)+hornerMoment v (t+7) at h3
  rw [hW] at h3
  rw [hV] at h3
  change pairBlockEnvelope (t+7) 7 v (t+11) = 10*J-38*L-H+64*T+35*U+56*B at h4
  change pairBlockEnvelope (t+7) 7 v (t+12) = J-9*L+29*T+35*U+70*B at h5
  change pairBlockEnvelope (t+7) 7 v (t+13) = -L+8*T+21*U+56*B at h6
  change pairBlockEnvelope (t+7) 7 v (t+14) = T+7*U+28*B at h7
  change pairBlockEnvelope (t+7) 7 v (t+15) = U+8*B at h8
  change pairBlockEnvelope (t+7) 7 v (t+16) = B at h9
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change pairBlockEnvelope (t+7) 7 v (t+7)+pairBlockEnvelope (t+7) 7 v (t+8) = _
    rw [hlow,h1]
    ring
  · change pairBlockEnvelope (t+7) 7 v (t+8)+pairBlockEnvelope (t+7) 7 v (t+9) = _
    rw [h1,h2]
    ring
  · change pairBlockEnvelope (t+7) 7 v (t+9)+pairBlockEnvelope (t+7) 7 v (t+10) = _
    rw [h2,h3]
    ring
  · change pairBlockEnvelope (t+7) 7 v (t+10)+pairBlockEnvelope (t+7) 7 v (t+11) = _
    rw [h3,h4]
    ring
  · change pairBlockEnvelope (t+7) 7 v (t+11)+pairBlockEnvelope (t+7) 7 v (t+12) = _
    rw [h4,h5]
    ring
  · change pairBlockEnvelope (t+7) 7 v (t+12)+pairBlockEnvelope (t+7) 7 v (t+13) = _
    rw [h5,h6]
    ring
  · change pairBlockEnvelope (t+7) 7 v (t+13)+pairBlockEnvelope (t+7) 7 v (t+14) = _
    rw [h6,h7]
    ring
  · change pairBlockEnvelope (t+7) 7 v (t+14)+pairBlockEnvelope (t+7) 7 v (t+15) = _
    rw [h7,h8]
    ring
  · change pairBlockEnvelope (t+7) 7 v (t+15)+pairBlockEnvelope (t+7) 7 v (t+16) = _
    rw [h8,h9]
    ring
  · change pairBlockEnvelope (t+7) 7 v (t+16)+pairBlockEnvelope (t+7) 7 v (t+17) = _
    rw [h9,hz]
    ring

def tenPairWeight (R : ℝ) (i : ℕ) : ℝ :=
  match i with
  | 1 => R^9/362880+R^8/8064+3193*R^7/60480+43*R^6/2880+25381*R^5/17280-41*R^4/1152+161717*R^3/22680-2217*R^2/1120+10957*R/2520-1
  | 2 => R^9/40320+11*R^8/10080+1373*R^7/20160+173*R^6/360+3251*R^5/1152+11507*R^4/1440+50257*R^3/3360+11363*R^2/840+541*R/105
  | 3 => R^9/10080+43*R^8/10080+59*R^7/504+839*R^6/720+9403*R^5/1440+30421*R^4/1440+4383*R^3/112+3959*R^2/105+1493*R/105
  | 4 => R^9/4320+7*R^8/720+83*R^7/420+1427*R^6/720+16049*R^5/1440+13159*R^4/360+73913*R^3/1080+5981*R^2/90+2648*R/105
  | 5 => R^9/2880+41*R^8/2880+2587*R^7/10080+393*R^6/160+38993*R^5/2880+14081*R^4/320+59077*R^3/720+57259*R^2/720+3166*R/105
  | 6 => R^9/2880+R^8/72+2377*R^7/10080+173*R^6/80+33413*R^5/2880+593*R^4/16+49207*R^3/720+11837*R^2/180+2606*R/105
  | 7 => R^9/4320+13*R^8/1440+31*R^7/210+943*R^6/720+9863*R^5/1440+30917*R^4/1440+84349*R^3/2160+3349*R^2/90+293*R/21
  | 8 => R^9/10080+19*R^8/5040+151*R^7/2520+373*R^6/720+3817*R^5/1440+2939*R^4/360+4101*R^3/280+967*R^2/70+36*R/7
  | 9 => R^9/40320+37*R^8/40320+41*R^7/2880+347*R^6/2880+3487*R^5/5760+10579*R^4/5760+1823*R^3/560+3407*R^2/1120+9*R/8
  | 10 => R^9/362880+R^8/10080+13*R^7/8640+R^6/80+1069*R^5/17280+89*R^4/480+29531*R^3/90720+761*R^2/2520+R/9
  | _ => 0

set_option maxHeartbeats 12000000 in
theorem ten_pair_block_sum (b : ℕ → ℝ) (p : ℕ) (hp : 7 ≤ p) (hb : b 0 = 0)
    (i : ℕ) (hi : 0 < i) (hi' : i ≤ 10) :
    pairBlockEnvelope p 8 b (p+i) = ∑ j ∈ Finset.range p, tenPairWeight ((p : ℝ)+1-((j+1 : ℕ) : ℝ)) i * b (j+1) := by
  let M := hornerMass b p
  let W := hornerMoment b p
  let V := hornerSecondMoment b p
  let K := hornerMoment (jetPrefix (jetPrefix b)) p
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
  let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) p
  let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) p
  let U := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) p
  let B := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))))) p
  obtain ⟨hM,hW⟩ := horner_majorants_sum b p
  have hV := horner_second_moment_sum b p
  have hK := double_prefix_horner_moment b p
  have hH := triple_prefix_horner_moment b p
  have hJ := quadruple_prefix_horner_moment b p
  have hL := quintuple_prefix_horner_moment b p
  have hT := sextuple_prefix_horner_moment b p
  have hU := septuple_prefix_horner_moment b p
  have hB := octuple_prefix_horner_moment b p
  rw [Finset.sum_range_succ'] at hM hW hV hK hH hJ hL hT hU hB
  simp only [hb,mul_zero,add_zero] at hM hW hV hK hH hJ hL hT hU hB
  have hlin (v u t z a e c d f g : ℝ) : v*B+u*U+t*T+z*L+a*J+e*H+c*K+d*V+f*W+g*M =
      ∑ j ∈ Finset.range p, (v*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))*((p : ℝ)+8-((j+1 : ℕ) : ℝ))*((p : ℝ)+9-((j+1 : ℕ) : ℝ))/362880)+u*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))*((p : ℝ)+8-((j+1 : ℕ) : ℝ))/40320)+t*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))/5040)+z*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))/720)+a*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))/120)+e*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))/24)+c*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))/6)+d*(((p : ℝ)-((j+1 : ℕ) : ℝ))*((p : ℝ)+1-((j+1 : ℕ) : ℝ))/2)+f*(((p : ℝ)+1-((j+1 : ℕ) : ℝ)))+g*(1))*b (j+1) := by
    dsimp only [B,U,T,L,J,H,K,V,W,M]
    rw [hB,hU,hT,hL,hJ,hH,hK,hV,hW,hM,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ten_pair_block_rows b p hp
  interval_cases i
  · change pairBlockEnvelope p 8 b (p+1) = B-769*H+1023*J+351*K-769*L-M+255*T+U-97*V-82*W at h1
    rw [h1,show B-769*H+1023*J+351*K-769*L-M+255*T+U-97*V-82*W = (1)*B+(1)*U+(255)*T+(-769)*L+(1023)*J+(-769)*H+(351)*K+(-97)*V+(-82)*W+(-1)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring
  · change pairBlockEnvelope p 8 b (p+2) = 9*B-268*H+501*J+83*K-522*L+247*T+8*U-14*V-13*W at h2
    rw [h2,show 9*B-268*H+501*J+83*K-522*L+247*T+8*U-14*V-13*W = (9)*B+(8)*U+(247)*T+(-522)*L+(501)*J+(-268)*H+(83)*K+(-14)*V+(-13)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring
  · change pairBlockEnvelope p 8 b (p+3) = 36*B-70*H+198*J+13*K-303*L+219*T+28*U-V-W at h3
    rw [h3,show 36*B-70*H+198*J+13*K-303*L+219*T+28*U-V-W = (36)*B+(28)*U+(219)*T+(-303)*L+(198)*J+(-70)*H+(13)*K+(-1)*V+(-1)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring
  · change pairBlockEnvelope p 8 b (p+4) = 84*B-12*H+58*J+K-140*L+163*T+56*U at h4
    rw [h4,show 84*B-12*H+58*J+K-140*L+163*T+56*U = (84)*B+(56)*U+(163)*T+(-140)*L+(58)*J+(-12)*H+(1)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring
  · change pairBlockEnvelope p 8 b (p+5) = 126*B-H+11*J-47*L+93*T+70*U at h5
    rw [h5,show 126*B-H+11*J-47*L+93*T+70*U = (126)*B+(70)*U+(93)*T+(-47)*L+(11)*J+(-1)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring
  · change pairBlockEnvelope p 8 b (p+6) = 126*B+J-10*L+37*T+56*U at h6
    rw [h6,show 126*B+J-10*L+37*T+56*U = (126)*B+(56)*U+(37)*T+(-10)*L+(1)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring
  · change pairBlockEnvelope p 8 b (p+7) = 84*B-L+9*T+28*U at h7
    rw [h7,show 84*B-L+9*T+28*U = (84)*B+(28)*U+(9)*T+(-1)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring
  · change pairBlockEnvelope p 8 b (p+8) = 36*B+T+8*U at h8
    rw [h8,show 36*B+T+8*U = (36)*B+(8)*U+(1)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring
  · change pairBlockEnvelope p 8 b (p+9) = 9*B+U at h9
    rw [h9,show 9*B+U = (9)*B+(1)*U+(0)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring
  · change pairBlockEnvelope p 8 b (p+10) = B at h10
    rw [h10,show B = (1)*B+(0)*U+(0)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tenPairWeight]
    ring

set_option maxHeartbeats 10000000 in
theorem ten_pair_weight_rows_14 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 14) (hi : 0 < i) (hi' : i ≤ 10) :
    tenPairWeight ((14 : ℝ)+1-(k : ℝ)) i ≤ D 14 k (14+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [tenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 10000000 in
theorem ten_pair_weight_rows_15 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 15) (hi : 0 < i) (hi' : i ≤ 10) :
    tenPairWeight ((15 : ℝ)+1-(k : ℝ)) i ≤ D 15 k (15+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [tenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 10000000 in
theorem ten_pair_weight_rows_16 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 16) (hi : 0 < i) (hi' : i ≤ 10) :
    tenPairWeight ((16 : ℝ)+1-(k : ℝ)) i ≤ D 16 k (16+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [tenPairWeight,D,Nat.factorial]

theorem ten_pair_weight_rows_finite (p k i : ℕ) (hp : 14 ≤ p) (hp' : p ≤ 16)
    (hk : 0 < k) (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 10) :
    tenPairWeight ((p : ℝ)+1-(k : ℝ)) i ≤ D p k (p+i) := by
  interval_cases p
  · exact ten_pair_weight_rows_14 k i hk hkp hi hi'
  · exact ten_pair_weight_rows_15 k i hk hkp hi hi'
  · exact ten_pair_weight_rows_16 k i hk hkp hi hi'

theorem polynomial_degree_le_p_add_ten_goodman_finite (P : Polynomial ℂ) (p : ℕ) (hp : 14 ≤ p) (hp' : p ≤ 16)
    (hd : P.natDegree ≤ p+10) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+9
  · exact polynomial_degree_le_p_add_nine_goodman P p (by omega) hsmall h0 hv n hn
  by_cases hnd : n ≤ p+10
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 8 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 8 b n at h
    have he : p+(n-p) = n := by omega
    have hs := ten_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := ten_pair_weight_rows_finite p (j+1) (n-p) hp hp' (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

theorem polynomial_counterexample_degree_eleven_lower_finite (P : Polynomial ℂ) (p n : ℕ) (hp : 14 ≤ p) (hp' : p ≤ 16)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+11 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_ten_goodman_finite P p hp hp' (by omega) h0 hv n hn)) hbad

end Goodman
end
end
