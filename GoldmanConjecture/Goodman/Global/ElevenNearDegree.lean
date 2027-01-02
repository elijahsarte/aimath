module

public import Goodman.Global.TenNearUniform

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem nonuple_prefix_horner_moment (b : ℕ → ℝ) (p : ℕ) :
    hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))))) p = ∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)*((p : ℝ)+7-j)*((p : ℝ)+8-j)*((p : ℝ)+9-j)*((p : ℝ)+10-j)/3628800)*b j := by
  induction p with
  | zero => norm_num [hornerMoment,jetPrefix]
  | succ p ih =>
    have hM : hornerMass (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))))) (p+1) =
        hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))))) (p+1) :=
      (prefix_horner_moments (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))))) (p+1)).1
    rw [hornerMoment,ih,hM,octuple_prefix_horner_moment,
      Finset.sum_range_succ (f := fun j : ℕ => (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)*((((p+1 : ℕ) : ℝ))+9-j)/362880)*b j) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)*((((p+1 : ℕ) : ℝ))+9-j)*((((p+1 : ℕ) : ℝ))+10-j)/3628800)*b j) (n := p+1)]
    have he : (∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)*((p : ℝ)+6-j)*((p : ℝ)+7-j)*((p : ℝ)+8-j)*((p : ℝ)+9-j)*((p : ℝ)+10-j)/3628800)*b j) +
        (∑ j ∈ Finset.range (p+1), (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)*((((p+1 : ℕ) : ℝ))+9-j)/362880)*b j) =
        ∑ j ∈ Finset.range (p+1), (((((p+1 : ℕ) : ℝ))+1-j)*((((p+1 : ℕ) : ℝ))+2-j)*((((p+1 : ℕ) : ℝ))+3-j)*((((p+1 : ℕ) : ℝ))+4-j)*((((p+1 : ℕ) : ℝ))+5-j)*((((p+1 : ℕ) : ℝ))+6-j)*((((p+1 : ℕ) : ℝ))+7-j)*((((p+1 : ℕ) : ℝ))+8-j)*((((p+1 : ℕ) : ℝ))+9-j)*((((p+1 : ℕ) : ℝ))+10-j)/3628800)*b j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    push_cast at he ⊢
    linarith only [he]

set_option maxHeartbeats 20000000 in
theorem eleven_pair_block_rows (b : ℕ → ℝ) (p : ℕ) (hp : 8 ≤ p) :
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
    let E := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))))) p
    pairBlockEnvelope p 9 b (p+1) = B+E+1471*H-2561*J-545*K+2815*L+M-1793*T+511*U+127*V+110*W ∧
    pairBlockEnvelope p 9 b (p+2) = 9*B+10*E+434*H-1037*J-111*K+1524*L-1291*T+502*U+16*V+15*W ∧
    pairBlockEnvelope p 9 b (p+3) = 36*B+45*E+96*H-338*J-15*K+699*L-825*T+466*U+V+W ∧
    pairBlockEnvelope p 9 b (p+4) = 84*B+120*E+14*H-82*J-K+256*L-443*T+382*U ∧
    pairBlockEnvelope p 9 b (p+5) = 126*B+210*E+H-13*J+69*L-187*T+256*U ∧
    pairBlockEnvelope p 9 b (p+6) = 126*B+252*E-J+12*L-57*T+130*U ∧
    pairBlockEnvelope p 9 b (p+7) = 84*B+210*E+L-11*T+46*U ∧
    pairBlockEnvelope p 9 b (p+8) = 36*B+120*E-T+10*U ∧
    pairBlockEnvelope p 9 b (p+9) = 9*B+45*E+U ∧
    pairBlockEnvelope p 9 b (p+10) = B+10*E ∧
    pairBlockEnvelope p 9 b (p+11) = E := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, p = t+8 := ⟨p-8,by omega⟩
  subst p
  let v := jetPrefix b
  let a := jetPrefix v
  let c := jetPrefix a
  let w := jetPrefix c
  let y := jetPrefix w
  let x := jetPrefix y
  let z := jetPrefix x
  let q := jetPrefix z
  let g := jetPrefix q
  let M := hornerMass b (t+8)
  let W := hornerMoment b (t+8)
  let V := hornerSecondMoment b (t+8)
  let K := hornerMoment (jetPrefix (jetPrefix b)) (t+8)
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) (t+8)
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) (t+8)
  let L := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))) (t+8)
  let T := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))) (t+8)
  let U := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))) (t+8)
  let B := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))))))) (t+8)
  let E := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))))) (t+8)
  have hM : hornerMass v (t+8) = W := (prefix_horner_moments b (t+8)).1
  have hW : hornerMoment v (t+8) = V+W := (prefix_horner_moments b (t+8)).2
  have hV : hornerSecondMoment v (t+8) = K-V-W := by
    have hh := (prefix_horner_moments v (t+8)).2
    change K = hornerSecondMoment v (t+8)+hornerMoment v (t+8) at hh
    linarith only [hh,hW]
  have hstep (d : ℕ → ℝ) (j : ℕ) : jetPrefix d (j+1) = jetPrefix d j+d (j+1) := by
    simpa only [jetPrefix_eq_mass] using (show hornerMass d (j+1) = hornerMass d j+d (j+1) from rfl)
  have hv0 : v (t+8) = M := jetPrefix_eq_mass b (t+8)
  have ha0 : a (t+8) = W := by
    change jetPrefix v (t+8) = W
    rw [jetPrefix_eq_mass,hM]
  have hc0 : c (t+8) = V+W := by
    change jetPrefix (jetPrefix v) (t+8) = V+W
    rw [jetPrefix_eq_mass,(prefix_horner_moments v (t+8)).1,hW]
  have hw0 : w (t+8) = K := by
    change jetPrefix c (t+8) = K
    exact (jetPrefix_eq_mass c (t+8)).trans ((prefix_horner_moments a (t+8)).1)
  have hy0 : y (t+8) = H := by
    change jetPrefix w (t+8) = H
    exact (jetPrefix_eq_mass w (t+8)).trans ((prefix_horner_moments c (t+8)).1)
  have hx0 : x (t+8) = J := by
    change jetPrefix y (t+8) = J
    exact (jetPrefix_eq_mass y (t+8)).trans ((prefix_horner_moments w (t+8)).1)
  have hz0 : z (t+8) = L := by
    change jetPrefix x (t+8) = L
    exact (jetPrefix_eq_mass x (t+8)).trans ((prefix_horner_moments y (t+8)).1)
  have hq0 : q (t+8) = T := by
    change jetPrefix z (t+8) = T
    exact (jetPrefix_eq_mass z (t+8)).trans ((prefix_horner_moments x (t+8)).1)
  have hg0 : g (t+8) = U := by
    change jetPrefix q (t+8) = U
    exact (jetPrefix_eq_mass q (t+8)).trans ((prefix_horner_moments z (t+8)).1)
  have ha1 : a (t+7) = -M+W := by
    have hh := hstep v (t+7)
    change a (t+8) = a (t+7)+v (t+8) at hh
    linarith only [hh,ha0,hv0]
  have hc1 : c (t+7) = V := by
    have hh := hstep a (t+7)
    change c (t+8) = c (t+7)+a (t+8) at hh
    linarith only [hh,hc0,ha0]
  have hc2 : c (t+6) = M+V-W := by
    have hh := hstep a (t+6)
    change c (t+7) = c (t+6)+a (t+7) at hh
    linarith only [hh,hc1,ha1]
  have hw1 : w (t+7) = K-V-W := by
    have hh := hstep c (t+7)
    change w (t+8) = w (t+7)+c (t+8) at hh
    linarith only [hh,hw0,hc0]
  have hw2 : w (t+6) = K-2*V-W := by
    have hh := hstep c (t+6)
    change w (t+7) = w (t+6)+c (t+7) at hh
    linarith only [hh,hw1,hc1]
  have hw3 : w (t+5) = K-M-3*V := by
    have hh := hstep c (t+5)
    change w (t+6) = w (t+5)+c (t+6) at hh
    linarith only [hh,hw2,hc2]
  have hy1 : y (t+7) = H-K := by
    have hh := hstep w (t+7)
    change y (t+8) = y (t+7)+w (t+8) at hh
    linarith only [hh,hy0,hw0]
  have hy2 : y (t+6) = H-2*K+V+W := by
    have hh := hstep w (t+6)
    change y (t+7) = y (t+6)+w (t+7) at hh
    linarith only [hh,hy1,hw1]
  have hy3 : y (t+5) = H-3*K+3*V+2*W := by
    have hh := hstep w (t+5)
    change y (t+6) = y (t+5)+w (t+6) at hh
    linarith only [hh,hy2,hw2]
  have hy4 : y (t+4) = H-4*K+M+6*V+2*W := by
    have hh := hstep w (t+4)
    change y (t+5) = y (t+4)+w (t+5) at hh
    linarith only [hh,hy3,hw3]
  have hx1 : x (t+7) = -H+J := by
    have hh := hstep y (t+7)
    change x (t+8) = x (t+7)+y (t+8) at hh
    linarith only [hh,hx0,hy0]
  have hx2 : x (t+6) = -2*H+J+K := by
    have hh := hstep y (t+6)
    change x (t+7) = x (t+6)+y (t+7) at hh
    linarith only [hh,hx1,hy1]
  have hx3 : x (t+5) = -3*H+J+3*K-V-W := by
    have hh := hstep y (t+5)
    change x (t+6) = x (t+5)+y (t+6) at hh
    linarith only [hh,hx2,hy2]
  have hx4 : x (t+4) = -4*H+J+6*K-4*V-3*W := by
    have hh := hstep y (t+4)
    change x (t+5) = x (t+4)+y (t+5) at hh
    linarith only [hh,hx3,hy3]
  have hx5 : x (t+3) = -5*H+J+10*K-M-10*V-5*W := by
    have hh := hstep y (t+3)
    change x (t+4) = x (t+3)+y (t+4) at hh
    linarith only [hh,hx4,hy4]
  have hz1 : z (t+7) = -J+L := by
    have hh := hstep x (t+7)
    change z (t+8) = z (t+7)+x (t+8) at hh
    linarith only [hh,hz0,hx0]
  have hz2 : z (t+6) = H-2*J+L := by
    have hh := hstep x (t+6)
    change z (t+7) = z (t+6)+x (t+7) at hh
    linarith only [hh,hz1,hx1]
  have hz3 : z (t+5) = 3*H-3*J-K+L := by
    have hh := hstep x (t+5)
    change z (t+6) = z (t+5)+x (t+6) at hh
    linarith only [hh,hz2,hx2]
  have hz4 : z (t+4) = 6*H-4*J-4*K+L+V+W := by
    have hh := hstep x (t+4)
    change z (t+5) = z (t+4)+x (t+5) at hh
    linarith only [hh,hz3,hx3]
  have hz5 : z (t+3) = 10*H-5*J-10*K+L+5*V+4*W := by
    have hh := hstep x (t+3)
    change z (t+4) = z (t+3)+x (t+4) at hh
    linarith only [hh,hz4,hx4]
  have hz6 : z (t+2) = 15*H-6*J-20*K+L+M+15*V+9*W := by
    have hh := hstep x (t+2)
    change z (t+3) = z (t+2)+x (t+3) at hh
    linarith only [hh,hz5,hx5]
  have hq1 : q (t+7) = -L+T := by
    have hh := hstep z (t+7)
    change q (t+8) = q (t+7)+z (t+8) at hh
    linarith only [hh,hq0,hz0]
  have hq2 : q (t+6) = J-2*L+T := by
    have hh := hstep z (t+6)
    change q (t+7) = q (t+6)+z (t+7) at hh
    linarith only [hh,hq1,hz1]
  have hq3 : q (t+5) = -H+3*J-3*L+T := by
    have hh := hstep z (t+5)
    change q (t+6) = q (t+5)+z (t+6) at hh
    linarith only [hh,hq2,hz2]
  have hq4 : q (t+4) = -4*H+6*J+K-4*L+T := by
    have hh := hstep z (t+4)
    change q (t+5) = q (t+4)+z (t+5) at hh
    linarith only [hh,hq3,hz3]
  have hq5 : q (t+3) = -10*H+10*J+5*K-5*L+T-V-W := by
    have hh := hstep z (t+3)
    change q (t+4) = q (t+3)+z (t+4) at hh
    linarith only [hh,hq4,hz4]
  have hq6 : q (t+2) = -20*H+15*J+15*K-6*L+T-6*V-5*W := by
    have hh := hstep z (t+2)
    change q (t+3) = q (t+2)+z (t+3) at hh
    linarith only [hh,hq5,hz5]
  have hq7 : q (t+1) = -35*H+21*J+35*K-7*L-M+T-21*V-14*W := by
    have hh := hstep z (t+1)
    change q (t+2) = q (t+1)+z (t+2) at hh
    linarith only [hh,hq6,hz6]
  have hg1 : g (t+7) = -T+U := by
    have hh := hstep q (t+7)
    change g (t+8) = g (t+7)+q (t+8) at hh
    linarith only [hh,hg0,hq0]
  have hg2 : g (t+6) = L-2*T+U := by
    have hh := hstep q (t+6)
    change g (t+7) = g (t+6)+q (t+7) at hh
    linarith only [hh,hg1,hq1]
  have hg3 : g (t+5) = -J+3*L-3*T+U := by
    have hh := hstep q (t+5)
    change g (t+6) = g (t+5)+q (t+6) at hh
    linarith only [hh,hg2,hq2]
  have hg4 : g (t+4) = H-4*J+6*L-4*T+U := by
    have hh := hstep q (t+4)
    change g (t+5) = g (t+4)+q (t+5) at hh
    linarith only [hh,hg3,hq3]
  have hg5 : g (t+3) = 5*H-10*J-K+10*L-5*T+U := by
    have hh := hstep q (t+3)
    change g (t+4) = g (t+3)+q (t+4) at hh
    linarith only [hh,hg4,hq4]
  have hg6 : g (t+2) = 15*H-20*J-6*K+15*L-6*T+U+V+W := by
    have hh := hstep q (t+2)
    change g (t+3) = g (t+2)+q (t+3) at hh
    linarith only [hh,hg5,hq5]
  have hg7 : g (t+1) = 35*H-35*J-21*K+21*L-7*T+U+7*V+6*W := by
    have hh := hstep q (t+1)
    change g (t+2) = g (t+1)+q (t+2) at hh
    linarith only [hh,hg6,hq6]
  have hg8 : g t = 70*H-56*J-56*K+28*L+M-8*T+U+28*V+20*W := by
    have hh := hstep q t
    change g (t+1) = g t+q (t+1) at hh
    linarith only [hh,hg7,hq7]
  have hbase (j : ℕ) (hj : j ≤ t+8) : pairBlockBase (t+8) g j = g j := by
    rw [pairBlockBase,ite_eq_left hj]
  have hbase_hi (j : ℕ) (hj : t+10 < j) : pairBlockBase (t+8) g j = 0 := by
    rw [pairBlockBase,ite_eq_right (show ¬j ≤ t+8 by omega),ite_eq_right (show j ≠ t+8+1 by omega),ite_eq_right (show j ≠ t+8+2 by omega)]
  have hlow : pairBlockEnvelope (t+8) 8 v (t+8) = 1120*H-1792*J-448*K+1792*L+M-1024*T+256*U+112*V+96*W := by
    change ((((((((pairBlockBase (t+8) g t+pairBlockBase (t+8) g (t+1))+(pairBlockBase (t+8) g (t+1)+pairBlockBase (t+8) g (t+2)))+((pairBlockBase (t+8) g (t+1)+pairBlockBase (t+8) g (t+2))+(pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))))+(((pairBlockBase (t+8) g (t+1)+pairBlockBase (t+8) g (t+2))+(pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3)))+((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))))+((((pairBlockBase (t+8) g (t+1)+pairBlockBase (t+8) g (t+2))+(pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3)))+((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))))+(((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))))))+(((((pairBlockBase (t+8) g (t+1)+pairBlockBase (t+8) g (t+2))+(pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3)))+((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))))+(((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))))+((((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))))+(((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6)))))))+((((((pairBlockBase (t+8) g (t+1)+pairBlockBase (t+8) g (t+2))+(pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3)))+((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))))+(((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))))+((((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))))+(((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))))))+(((((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))))+(((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6)))))+((((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))))+(((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6)))+((pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))+(pairBlockBase (t+8) g (t+6)+pairBlockBase (t+8) g (t+7))))))))+(((((((pairBlockBase (t+8) g (t+1)+pairBlockBase (t+8) g (t+2))+(pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3)))+((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))))+(((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))))+((((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))))+(((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))))))+(((((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))))+(((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6)))))+((((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))))+(((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6)))+((pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))+(pairBlockBase (t+8) g (t+6)+pairBlockBase (t+8) g (t+7)))))))+((((((pairBlockBase (t+8) g (t+2)+pairBlockBase (t+8) g (t+3))+(pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4)))+((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))))+(((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6)))))+((((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))))+(((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6)))+((pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))+(pairBlockBase (t+8) g (t+6)+pairBlockBase (t+8) g (t+7))))))+(((((pairBlockBase (t+8) g (t+3)+pairBlockBase (t+8) g (t+4))+(pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5)))+((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))))+(((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6)))+((pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))+(pairBlockBase (t+8) g (t+6)+pairBlockBase (t+8) g (t+7)))))+((((pairBlockBase (t+8) g (t+4)+pairBlockBase (t+8) g (t+5))+(pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6)))+((pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))+(pairBlockBase (t+8) g (t+6)+pairBlockBase (t+8) g (t+7))))+(((pairBlockBase (t+8) g (t+5)+pairBlockBase (t+8) g (t+6))+(pairBlockBase (t+8) g (t+6)+pairBlockBase (t+8) g (t+7)))+((pairBlockBase (t+8) g (t+6)+pairBlockBase (t+8) g (t+7))+(pairBlockBase (t+8) g (t+7)+pairBlockBase (t+8) g (t+8))))))))) = _
    rw [hbase (t+8) (by omega),hbase (t+7) (by omega),hbase (t+6) (by omega),hbase (t+5) (by omega),hbase (t+4) (by omega),hbase (t+3) (by omega),hbase (t+2) (by omega),hbase (t+1) (by omega),hbase t (by omega),hg0,hg1,hg2,hg3,hg4,hg5,hg6,hg7,hg8]
    ring
  have hz : pairBlockEnvelope (t+8) 8 v (t+19) = 0 := by
    change ((((((((pairBlockBase (t+8) g (t+11)+pairBlockBase (t+8) g (t+12))+(pairBlockBase (t+8) g (t+12)+pairBlockBase (t+8) g (t+13)))+((pairBlockBase (t+8) g (t+12)+pairBlockBase (t+8) g (t+13))+(pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))))+(((pairBlockBase (t+8) g (t+12)+pairBlockBase (t+8) g (t+13))+(pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14)))+((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))))+((((pairBlockBase (t+8) g (t+12)+pairBlockBase (t+8) g (t+13))+(pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14)))+((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))))+(((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))))))+(((((pairBlockBase (t+8) g (t+12)+pairBlockBase (t+8) g (t+13))+(pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14)))+((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))))+(((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))))+((((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))))+(((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17)))))))+((((((pairBlockBase (t+8) g (t+12)+pairBlockBase (t+8) g (t+13))+(pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14)))+((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))))+(((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))))+((((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))))+(((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))))))+(((((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))))+(((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17)))))+((((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))))+(((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17)))+((pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))+(pairBlockBase (t+8) g (t+17)+pairBlockBase (t+8) g (t+18))))))))+(((((((pairBlockBase (t+8) g (t+12)+pairBlockBase (t+8) g (t+13))+(pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14)))+((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))))+(((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))))+((((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))))+(((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))))))+(((((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))))+(((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17)))))+((((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))))+(((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17)))+((pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))+(pairBlockBase (t+8) g (t+17)+pairBlockBase (t+8) g (t+18)))))))+((((((pairBlockBase (t+8) g (t+13)+pairBlockBase (t+8) g (t+14))+(pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15)))+((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))))+(((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17)))))+((((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))))+(((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17)))+((pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))+(pairBlockBase (t+8) g (t+17)+pairBlockBase (t+8) g (t+18))))))+(((((pairBlockBase (t+8) g (t+14)+pairBlockBase (t+8) g (t+15))+(pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16)))+((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))))+(((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17)))+((pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))+(pairBlockBase (t+8) g (t+17)+pairBlockBase (t+8) g (t+18)))))+((((pairBlockBase (t+8) g (t+15)+pairBlockBase (t+8) g (t+16))+(pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17)))+((pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))+(pairBlockBase (t+8) g (t+17)+pairBlockBase (t+8) g (t+18))))+(((pairBlockBase (t+8) g (t+16)+pairBlockBase (t+8) g (t+17))+(pairBlockBase (t+8) g (t+17)+pairBlockBase (t+8) g (t+18)))+((pairBlockBase (t+8) g (t+17)+pairBlockBase (t+8) g (t+18))+(pairBlockBase (t+8) g (t+18)+pairBlockBase (t+8) g (t+19))))))))) = 0
    norm_num [hbase_hi (t+11) (by omega),hbase_hi (t+12) (by omega),hbase_hi (t+13) (by omega),hbase_hi (t+14) (by omega),hbase_hi (t+15) (by omega),hbase_hi (t+16) (by omega),hbase_hi (t+17) (by omega),hbase_hi (t+18) (by omega),hbase_hi (t+19) (by omega)]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ten_pair_block_rows v (t+8) (by omega)
  change pairBlockEnvelope (t+8) 8 v (t+9) = E-769*J+1023*L+351*H-769*T-hornerMass v (t+8)+255*U+B-97*hornerSecondMoment v (t+8)-82*hornerMoment v (t+8) at h1
  rw [hM] at h1
  rw [hW] at h1
  rw [hV] at h1
  change pairBlockEnvelope (t+8) 8 v (t+10) = 9*E-268*J+501*L+83*H-522*T+247*U+8*B-14*hornerSecondMoment v (t+8)-13*hornerMoment v (t+8) at h2
  rw [hW] at h2
  rw [hV] at h2
  change pairBlockEnvelope (t+8) 8 v (t+11) = 36*E-70*J+198*L+13*H-303*T+219*U+28*B-hornerSecondMoment v (t+8)-hornerMoment v (t+8) at h3
  rw [hW] at h3
  rw [hV] at h3
  change pairBlockEnvelope (t+8) 8 v (t+12) = 84*E-12*J+58*L+H-140*T+163*U+56*B at h4
  change pairBlockEnvelope (t+8) 8 v (t+13) = 126*E-J+11*L-47*T+93*U+70*B at h5
  change pairBlockEnvelope (t+8) 8 v (t+14) = 126*E+L-10*T+37*U+56*B at h6
  change pairBlockEnvelope (t+8) 8 v (t+15) = 84*E-T+9*U+28*B at h7
  change pairBlockEnvelope (t+8) 8 v (t+16) = 36*E+U+8*B at h8
  change pairBlockEnvelope (t+8) 8 v (t+17) = 9*E+B at h9
  change pairBlockEnvelope (t+8) 8 v (t+18) = E at h10
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change pairBlockEnvelope (t+8) 8 v (t+8)+pairBlockEnvelope (t+8) 8 v (t+9) = _
    rw [hlow,h1]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+9)+pairBlockEnvelope (t+8) 8 v (t+10) = _
    rw [h1,h2]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+10)+pairBlockEnvelope (t+8) 8 v (t+11) = _
    rw [h2,h3]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+11)+pairBlockEnvelope (t+8) 8 v (t+12) = _
    rw [h3,h4]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+12)+pairBlockEnvelope (t+8) 8 v (t+13) = _
    rw [h4,h5]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+13)+pairBlockEnvelope (t+8) 8 v (t+14) = _
    rw [h5,h6]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+14)+pairBlockEnvelope (t+8) 8 v (t+15) = _
    rw [h6,h7]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+15)+pairBlockEnvelope (t+8) 8 v (t+16) = _
    rw [h7,h8]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+16)+pairBlockEnvelope (t+8) 8 v (t+17) = _
    rw [h8,h9]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+17)+pairBlockEnvelope (t+8) 8 v (t+18) = _
    rw [h9,h10]
    ring
  · change pairBlockEnvelope (t+8) 8 v (t+18)+pairBlockEnvelope (t+8) 8 v (t+19) = _
    rw [h10,hz]
    ring

def elevenPairWeight (R : ℝ) (i : ℕ) : ℝ :=
  match i with
  | 1 => R^10/3628800+11*R^9/725760+787*R^8/60480+389*R^7/120960+94993*R^6/172800+163*R^5/6912+1776203*R^4/362880-185081*R^3/181440+405343*R^2/50400-6317*R/2520+1
  | 2 => R^10/362880+R^9/6720+17*R^8/1080+1331*R^7/10080+17857*R^6/17280+11473*R^5/2880+2041609*R^4/181440+22003*R^3/1260+11303*R^2/720+759*R/140
  | 3 => R^10/80640+53*R^9/80640+209*R^8/8064+13357*R^7/40320+28679*R^6/11520+130403*R^5/11520+128717*R^4/4032+359893*R^3/6720+13457*R^2/280+2421*R/140
  | 4 => R^10/30240+13*R^9/7560+313*R^8/6720+1553*R^7/2520+1693*R^6/360+15797*R^5/720+3810553*R^4/60480+1621027*R^3/15120+490117*R^2/5040+14797*R/420
  | 5 => R^10/17280+17*R^9/5760+31*R^8/448+17683*R^7/20160+38003*R^6/5760+176609*R^5/5760+38039*R^4/432+72011*R^3/480+22895*R^2/168+6921*R/140
  | 6 => R^10/14400+R^9/288+307*R^8/4032+4661*R^7/5040+97723*R^6/14400+8951*R^5/288+16985*R^4/192+107917*R^3/720+379887*R^2/2800+1375*R/28
  | 7 => R^10/17280+49*R^9/17280+67*R^8/1120+14173*R^7/20160+28999*R^6/5760+130507*R^5/5760+550291*R^4/8640+462059*R^3/4320+484921*R^2/5040+971*R/28
  | 8 => R^10/30240+R^9/630+73*R^8/2240+941*R^7/2520+377*R^6/144+8341*R^5/720+1943779*R^4/60480+269303*R^3/5040+80153*R^2/1680+479*R/28
  | 9 => R^10/80640+47*R^9/80640+59*R^8/5040+757*R^7/5760+10427*R^6/11520+45449*R^5/11520+435893*R^4/40320+39867*R^3/2240+3533*R^2/224+45*R/8
  | 10 => R^10/362880+23*R^9/181440+151*R^8/60480+119*R^7/4320+3229*R^6/17280+6947*R^5/8640+197741*R^4/90720+161353*R^3/45360+263*R^2/84+10*R/9
  | 11 => R^10/3628800+R^9/80640+29*R^8/120960+R^7/384+3013*R^6/172800+19*R^5/256+4523*R^4/22680+1303*R^3/4032+7129*R^2/25200+R/10
  | _ => 0

set_option maxHeartbeats 20000000 in
theorem eleven_pair_block_sum (b : ℕ → ℝ) (p : ℕ) (hp : 8 ≤ p) (hb : b 0 = 0)
    (i : ℕ) (hi : 0 < i) (hi' : i ≤ 11) :
    pairBlockEnvelope p 9 b (p+i) = ∑ j ∈ Finset.range p, elevenPairWeight ((p : ℝ)+1-((j+1 : ℕ) : ℝ)) i * b (j+1) := by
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
  let E := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix (jetPrefix b))))))))) p
  obtain ⟨hM,hW⟩ := horner_majorants_sum b p
  have hV := horner_second_moment_sum b p
  have hK := double_prefix_horner_moment b p
  have hH := triple_prefix_horner_moment b p
  have hJ := quadruple_prefix_horner_moment b p
  have hL := quintuple_prefix_horner_moment b p
  have hT := sextuple_prefix_horner_moment b p
  have hU := septuple_prefix_horner_moment b p
  have hB := octuple_prefix_horner_moment b p
  have hE := nonuple_prefix_horner_moment b p
  rw [Finset.sum_range_succ'] at hM hW hV hK hH hJ hL hT hU hB hE
  simp only [hb,mul_zero,add_zero] at hM hW hV hK hH hJ hL hT hU hB hE
  have hlin (v u t z a e c d f g h : ℝ) : v*E+u*B+t*U+z*T+a*L+e*J+c*H+d*K+f*V+g*W+h*M =
      ∑ j ∈ Finset.range p, (v*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))*((p : ℝ)+8-((j+1 : ℕ) : ℝ))*((p : ℝ)+9-((j+1 : ℕ) : ℝ))*((p : ℝ)+10-((j+1 : ℕ) : ℝ))/3628800)+u*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))*((p : ℝ)+8-((j+1 : ℕ) : ℝ))*((p : ℝ)+9-((j+1 : ℕ) : ℝ))/362880)+t*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))*((p : ℝ)+8-((j+1 : ℕ) : ℝ))/40320)+z*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))*((p : ℝ)+7-((j+1 : ℕ) : ℝ))/5040)+a*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))*((p : ℝ)+6-((j+1 : ℕ) : ℝ))/720)+e*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ))/120)+c*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))/24)+d*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))/6)+f*(((p : ℝ)-((j+1 : ℕ) : ℝ))*((p : ℝ)+1-((j+1 : ℕ) : ℝ))/2)+g*(((p : ℝ)+1-((j+1 : ℕ) : ℝ)))+h*(1))*b (j+1) := by
    dsimp only [E,B,U,T,L,J,H,K,V,W,M]
    rw [hE,hB,hU,hT,hL,hJ,hH,hK,hV,hW,hM,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := eleven_pair_block_rows b p hp
  interval_cases i
  · change pairBlockEnvelope p 9 b (p+1) = B+E+1471*H-2561*J-545*K+2815*L+M-1793*T+511*U+127*V+110*W at h1
    rw [h1,show B+E+1471*H-2561*J-545*K+2815*L+M-1793*T+511*U+127*V+110*W = (1)*E+(1)*B+(511)*U+(-1793)*T+(2815)*L+(-2561)*J+(1471)*H+(-545)*K+(127)*V+(110)*W+(1)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+2) = 9*B+10*E+434*H-1037*J-111*K+1524*L-1291*T+502*U+16*V+15*W at h2
    rw [h2,show 9*B+10*E+434*H-1037*J-111*K+1524*L-1291*T+502*U+16*V+15*W = (10)*E+(9)*B+(502)*U+(-1291)*T+(1524)*L+(-1037)*J+(434)*H+(-111)*K+(16)*V+(15)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+3) = 36*B+45*E+96*H-338*J-15*K+699*L-825*T+466*U+V+W at h3
    rw [h3,show 36*B+45*E+96*H-338*J-15*K+699*L-825*T+466*U+V+W = (45)*E+(36)*B+(466)*U+(-825)*T+(699)*L+(-338)*J+(96)*H+(-15)*K+(1)*V+(1)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+4) = 84*B+120*E+14*H-82*J-K+256*L-443*T+382*U at h4
    rw [h4,show 84*B+120*E+14*H-82*J-K+256*L-443*T+382*U = (120)*E+(84)*B+(382)*U+(-443)*T+(256)*L+(-82)*J+(14)*H+(-1)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+5) = 126*B+210*E+H-13*J+69*L-187*T+256*U at h5
    rw [h5,show 126*B+210*E+H-13*J+69*L-187*T+256*U = (210)*E+(126)*B+(256)*U+(-187)*T+(69)*L+(-13)*J+(1)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+6) = 126*B+252*E-J+12*L-57*T+130*U at h6
    rw [h6,show 126*B+252*E-J+12*L-57*T+130*U = (252)*E+(126)*B+(130)*U+(-57)*T+(12)*L+(-1)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+7) = 84*B+210*E+L-11*T+46*U at h7
    rw [h7,show 84*B+210*E+L-11*T+46*U = (210)*E+(84)*B+(46)*U+(-11)*T+(1)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+8) = 36*B+120*E-T+10*U at h8
    rw [h8,show 36*B+120*E-T+10*U = (120)*E+(36)*B+(10)*U+(-1)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+9) = 9*B+45*E+U at h9
    rw [h9,show 9*B+45*E+U = (45)*E+(9)*B+(1)*U+(0)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+10) = B+10*E at h10
    rw [h10,show B+10*E = (10)*E+(1)*B+(0)*U+(0)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring
  · change pairBlockEnvelope p 9 b (p+11) = E at h11
    rw [h11,show E = (1)*E+(0)*B+(0)*U+(0)*T+(0)*L+(0)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elevenPairWeight]
    ring

set_option maxHeartbeats 12000000 in
theorem eleven_pair_weight_rows_16 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 16) (hi : 0 < i) (hi' : i ≤ 11) :
    elevenPairWeight ((16 : ℝ)+1-(k : ℝ)) i ≤ D 16 k (16+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 12000000 in
theorem eleven_pair_weight_rows_17 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 17) (hi : 0 < i) (hi' : i ≤ 11) :
    elevenPairWeight ((17 : ℝ)+1-(k : ℝ)) i ≤ D 17 k (17+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 12000000 in
theorem eleven_pair_weight_rows_18 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 18) (hi : 0 < i) (hi' : i ≤ 11) :
    elevenPairWeight ((18 : ℝ)+1-(k : ℝ)) i ≤ D 18 k (18+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [elevenPairWeight,D,Nat.factorial]

theorem eleven_pair_weight_rows_finite (p k i : ℕ) (hp : 16 ≤ p) (hp' : p ≤ 18)
    (hk : 0 < k) (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 11) :
    elevenPairWeight ((p : ℝ)+1-(k : ℝ)) i ≤ D p k (p+i) := by
  interval_cases p
  · exact eleven_pair_weight_rows_16 k i hk hkp hi hi'
  · exact eleven_pair_weight_rows_17 k i hk hkp hi hi'
  · exact eleven_pair_weight_rows_18 k i hk hkp hi hi'

theorem polynomial_degree_le_p_add_eleven_goodman_finite (P : Polynomial ℂ) (p : ℕ) (hp : 16 ≤ p) (hp' : p ≤ 18)
    (hd : P.natDegree ≤ p+11) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+10
  · exact polynomial_degree_le_p_add_ten_goodman P p (by omega) hsmall h0 hv n hn
  by_cases hnd : n ≤ p+11
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 9 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 9 b n at h
    have he : p+(n-p) = n := by omega
    have hs := eleven_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := eleven_pair_weight_rows_finite p (j+1) (n-p) hp hp' (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

theorem polynomial_counterexample_degree_twelve_lower_finite (P : Polynomial ℂ) (p n : ℕ) (hp : 16 ≤ p) (hp' : p ≤ 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+12 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_eleven_goodman_finite P p hp hp' (by omega) h0 hv n hn)) hbad

end Goodman
end
end
