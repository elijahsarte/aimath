module

public import Goodman.Global.FourNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Fourth rising moment of the initial coefficient jet. -/
theorem triple_prefix_horner_moment (b : ℕ → ℝ) (p : ℕ) :
    hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p =
      ∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)/24)*b j := by
  induction p with
  | zero => norm_num [hornerMoment,jetPrefix]
  | succ p ih =>
    have hM : hornerMass (jetPrefix (jetPrefix (jetPrefix b))) (p+1) =
        hornerMoment (jetPrefix (jetPrefix b)) (p+1) :=
      (prefix_horner_moments (jetPrefix (jetPrefix b)) (p+1)).1
    rw [hornerMoment,ih,hM,double_prefix_horner_moment,
      Finset.sum_range_succ (f := fun j : ℕ => ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)/6)*b j) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)/24)*b j) (n := p+1)]
    have he : (∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)/24)*b j) +
        (∑ j ∈ Finset.range (p+1), ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)/6)*b j) =
        ∑ j ∈ Finset.range (p+1), ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)/24)*b j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    push_cast at he ⊢
    linarith only [he]

/-- Five exterior factors, preserving the two-root cancellation at the base. -/
theorem five_pair_block_rows (b : ℕ → ℝ) (p : ℕ) (hp : 2 ≤ p) :
    let M := hornerMass b p
    let W := hornerMoment b p
    let V := hornerSecondMoment b p
    let K := hornerMoment (jetPrefix (jetPrefix b)) p
    let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
    pairBlockEnvelope p 3 b (p+1) = H+K+7*V+2*W+M ∧
    pairBlockEnvelope p 3 b (p+2) = 4*H+3*K+4*V+3*W ∧
    pairBlockEnvelope p 3 b (p+3) = 6*H+3*K+V+W ∧
    pairBlockEnvelope p 3 b (p+4) = 4*H+K ∧
    pairBlockEnvelope p 3 b (p+5) = H := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, p = t+2 := ⟨p-2,by omega⟩
  subst p
  let v := jetPrefix b
  let w := jetPrefix (jetPrefix v)
  have hM : hornerMass v (t+2) = hornerMoment b (t+2) := (prefix_horner_moments b (t+2)).1
  have hW : hornerMoment v (t+2) = hornerSecondMoment b (t+2)+hornerMoment b (t+2) := (prefix_horner_moments b (t+2)).2
  have hV : hornerSecondMoment v (t+2) = hornerMoment (jetPrefix (jetPrefix b)) (t+2)-hornerSecondMoment b (t+2)-hornerMoment b (t+2) := by
    have hh := (prefix_horner_moments v (t+2)).2
    change hornerMoment (jetPrefix (jetPrefix b)) (t+2) = hornerSecondMoment v (t+2)+hornerMoment v (t+2) at hh
    linarith only [hh,hW]
  have hw (j : ℕ) : w j = hornerSecondMoment b j+hornerMoment b j := by
    dsimp only [w,v]
    rw [jetPrefix_eq_mass,(prefix_horner_moments (jetPrefix b) j).1,(prefix_horner_moments b j).2]
  have hVstep (j : ℕ) : hornerSecondMoment b (j+1) = hornerSecondMoment b j+hornerMoment b j := rfl
  have hw1 : w (t+1) = hornerSecondMoment b (t+2) := by
    rw [hw,hVstep (t+1)]
  have hw0 : w t = hornerSecondMoment b (t+2)-hornerMoment b (t+2)+hornerMass b (t+2) := by
    rw [hw,hVstep (t+1),hVstep t]
    change _ = _ + hornerMoment b (t+1) - (hornerMoment b (t+1)+hornerMass b (t+2))+hornerMass b (t+2)
    ring
  have hbase (j : ℕ) (hj : j ≤ t+2) : pairBlockBase (t+2) w j = w j := by
    rw [pairBlockBase,ite_eq_left hj]
  have hlow : pairBlockEnvelope (t+2) 2 v (t+2) = 4*hornerSecondMoment b (t+2)+hornerMass b (t+2) := by
    change (pairBlockBase (t+2) w t+pairBlockBase (t+2) w (t+1))+(pairBlockBase (t+2) w (t+1)+pairBlockBase (t+2) w (t+2)) = _
    rw [hbase t (by omega),hbase (t+1) (by omega),hbase (t+2) le_rfl,hw0,hw1,hw]
    ring
  have hbase_hi (j : ℕ) (hj : t+4 < j) : pairBlockBase (t+2) w j = 0 := by
    rw [pairBlockBase,ite_eq_right (show ¬j ≤ t+2 by omega),ite_eq_right (show j ≠ t+2+1 by omega),ite_eq_right (show j ≠ t+2+2 by omega)]
  have hz : pairBlockEnvelope (t+2) 2 v (t+7) = 0 := by
    change (pairBlockBase (t+2) w (t+5)+pairBlockBase (t+2) w (t+6))+(pairBlockBase (t+2) w (t+6)+pairBlockBase (t+2) w (t+7)) = 0
    norm_num [hbase_hi (t+5) (by omega),hbase_hi (t+6) (by omega),hbase_hi (t+7) (by omega)]
  have hr := four_pair_block_rows v (t+2) (by omega)
  change pairBlockEnvelope (t+2) 2 v (t+3) = _ ∧ _ at hr
  obtain ⟨h1,h2,h3,h4⟩ := hr
  change pairBlockEnvelope (t+2) 2 v (t+3) = hornerMoment (jetPrefix (jetPrefix v)) (t+2)+hornerSecondMoment v (t+2)+4*hornerMoment v (t+2)-hornerMass v (t+2) at h1
  change pairBlockEnvelope (t+2) 2 v (t+4) = 3*hornerMoment (jetPrefix (jetPrefix v)) (t+2)+2*hornerSecondMoment v (t+2)+3*hornerMoment v (t+2) at h2
  change pairBlockEnvelope (t+2) 2 v (t+5) = 3*hornerMoment (jetPrefix (jetPrefix v)) (t+2)+hornerSecondMoment v (t+2)+hornerMoment v (t+2) at h3
  change pairBlockEnvelope (t+2) 2 v (t+6) = hornerMoment (jetPrefix (jetPrefix v)) (t+2) at h4
  rw [hM,hW,hV] at h1
  rw [hW,hV] at h2 h3
  dsimp only [v] at h1 h2 h3 h4
  refine ⟨?_,?_,?_,?_,?_⟩
  · change pairBlockEnvelope (t+2) 2 v (t+2)+pairBlockEnvelope (t+2) 2 v (t+3) = _
    rw [hlow,h1]
    ring
  · change pairBlockEnvelope (t+2) 2 v (t+3)+pairBlockEnvelope (t+2) 2 v (t+4) = _
    rw [h1,h2]
    ring
  · change pairBlockEnvelope (t+2) 2 v (t+4)+pairBlockEnvelope (t+2) 2 v (t+5) = _
    rw [h2,h3]
    ring
  · change pairBlockEnvelope (t+2) 2 v (t+5)+pairBlockEnvelope (t+2) 2 v (t+6) = _
    rw [h3,h4]
    ring
  · change pairBlockEnvelope (t+2) 2 v (t+6)+pairBlockEnvelope (t+2) 2 v (t+7) = _
    rw [h4,hz,add_zero]

/-- Rewrite the first Goodman row using the preceding binomial index. -/
theorem d_first_choose_previous (p k r : ℕ) (hk : 0 < k) (hkp : k ≤ p)
    (hr : r+k = p+1) :
    (r : ℝ)*D p k (p+1) = 2*(k : ℝ)*((2*p+1).choose (r-1) : ℝ) := by
  have hr0 : 0 < r := by omega
  have hc : ((2*p+1).choose r : ℝ)*(r : ℝ) =
      ((2*p+1).choose (r-1) : ℝ)*((2*p+1-(r-1) : ℕ) : ℝ) := by
    have hh := Nat.choose_succ_right_eq (2*p+1) (r-1)
    rw [show r-1+1 = r by omega] at hh
    exact_mod_cast hh
  rw [show 2*p+1-(r-1) = p+k+1 by omega] at hc
  push_cast at hc
  rw [d_first_binomial p k hk hkp,show p-k+1 = r by omega]
  have hden : 0 < (p : ℝ)+k+1 := by positivity
  have hh := congrArg (fun x : ℝ => (2*(k : ℝ))*x) hc
  field_simp [hden.ne']; nlinarith only [hc,hh]

/-- Explicit fifth binomial coefficient, written without factorial division. -/
theorem choose_five_real (n : ℕ) (hn : 5 ≤ n) :
    120*(n.choose 5 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3)*((n : ℝ)-4) := by
  have hs (j : ℕ) (hj : j ≤ n) : (n.choose (j+1) : ℝ)*((j : ℝ)+1) = (n.choose j : ℝ)*((n : ℝ)-j) := by
    have he : (n.choose (j+1) : ℝ)*((j+1 : ℕ) : ℝ) = (n.choose j : ℝ)*((n-j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    rw [Nat.cast_sub hj] at he
    push_cast at he
    exact he
  have h2 := hs 1 (by omega)
  have h3 := hs 2 (by omega)
  have h4 := hs 3 (by omega)
  have h5 := hs 4 (by omega)
  norm_num [Nat.choose_one_right] at h2 h3 h4 h5
  have h23 := congrArg (fun x : ℝ => x*((n : ℝ)-2)) h2
  have h3' : 6*(n.choose 3 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2) := by nlinarith only [h23,h3]
  have h34 := congrArg (fun x : ℝ => x*((n : ℝ)-3)) h3'
  have h4' : 24*(n.choose 4 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3) := by nlinarith only [h34,h4]
  have h45 := congrArg (fun x : ℝ => x*((n : ℝ)-4)) h4'
  nlinarith only [h45,h5]

/-- First row dominates the five-factor envelope for p≥6. -/
theorem d_first_ge_five_pair_weight (p k r : ℕ) (hp : 6 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) :
    (r : ℝ)*((r : ℝ)+1)*((r : ℝ)+2)*((r : ℝ)+3)/24+
      (r : ℝ)*((r : ℝ)+1)*((r : ℝ)+2)/6+7*((r : ℝ)*((r : ℝ)-1)/2)+2*(r : ℝ)+1 ≤ D p k (p+1) := by
  let R : ℝ := r
  let w := R*(R+1)*(R+2)*(R+3)/24+R*(R+1)*(R+2)/6+7*(R*(R-1)/2)+2*R+1
  have hr1 : 1 ≤ r := by omega
  have hR : 0 < R := by dsimp only [R]; exact_mod_cast (show 0 < r by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrel := d_first_choose_previous p k r hk hkp hr
  change R*D p k (p+1) = _ at hrel
  change w ≤ D p k (p+1)
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [hrel]
  by_cases hsmall : r ≤ 5
  · have hC : ((13 : ℕ).choose (r-1) : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (r-1) (show 13 ≤ 2*p+1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    have hkmin : (7 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 7 ≤ r+k by omega)
    dsimp only [w,R]
    interval_cases r <;> norm_num [Nat.choose] at hmul hkmin ⊢ <;> linarith only [hmul,hkmin]
  have hr6 : 6 ≤ r := by omega
  have hRp : (6 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast hr6
  have hc : ∀ j : ℕ, 5 ≤ j → j ≤ p → (2*p+1).choose 5 ≤ (2*p+1).choose j := by
    intro j hj hjp
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j+1 = 5
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hC : ((2*r+1).choose 5 : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose 5 (show 2*r+1 ≤ 2*p+1 by omega)).trans (hc (r-1) (by omega) (by omega))
  have hmul := mul_le_mul hk' hC (by positivity : 0 ≤ ((2*r+1).choose 5 : ℝ)) (by positivity : 0 ≤ (k : ℝ))
  have hpoly := choose_five_real (2*r+1) (by omega)
  push_cast at hpoly
  change 120*((2*r+1).choose 5 : ℝ) = (2*R+1)*(2*R+1-1)*(2*R+1-2)*(2*R+1-3)*(2*R+1-4) at hpoly
  have hdiff : 0 ≤ 59*(R-6)^5+1560*(R-6)^4+15745*(R-6)^3+74040*(R-6)^2+153396*(R-6)+92880 := by
    have ht : 0 ≤ R-6 := sub_nonneg.mpr hRp
    positivity
  dsimp only [w]
  nlinarith only [hpoly,hmul,hdiff]

/-- The second row is at least six times the first at valence six or higher. -/
theorem d_second_ge_six_first (p k : ℕ) (hp : 6 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    6*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (6 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hpos : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : 6*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ 2*(p : ℝ)-4 by linarith only [hp']),
      mul_nonneg (show 0 ≤ 2*(p : ℝ)-11 by linarith only [hp']) (show 0 ≤ 2*(p : ℝ)+2 by positivity)]
  have he := d_target_step_identity p k (p+1) hk hkp (by omega)
  push_cast at he
  have hh := mul_le_mul_of_nonneg_right hratio (d_nonneg p k (p+1) hkp (by omega))
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [he,hh,ht]

/-- All five weight rows, using the first row and target monotonicity. -/
theorem five_pair_weight_rows (p k : ℕ) (hp : 6 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    let r := (p : ℝ)+1-k
    let H := r*(r+1)*(r+2)*(r+3)/24
    let K := r*(r+1)*(r+2)/6
    let V := r*(r-1)/2
    H+K+7*V+2*r+1 ≤ D p k (p+1) ∧
    4*H+3*K+4*V+3*r ≤ D p k (p+2) ∧
    6*H+3*K+V+r ≤ D p k (p+3) ∧
    4*H+K ≤ D p k (p+4) ∧ H ≤ D p k (p+5) := by
  let r := (p : ℝ)+1-k
  let H := r*(r+1)*(r+2)*(r+3)/24
  let K := r*(r+1)*(r+2)/6
  let V := r*(r-1)/2
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hr : 1 ≤ r := by dsimp [r]; linarith only [hkp']
  have hV : 0 ≤ V := by dsimp [V]; exact div_nonneg (mul_nonneg (by linarith only [hr]) (by linarith only [hr])) (by norm_num)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hcast : ((p+1-k : ℕ) : ℝ) = r := by
    dsimp only [r]
    rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
  have h1 := d_first_ge_five_pair_weight p k (p+1-k) hp hk hkp (by omega)
  rw [hcast] at h1
  change H+K+7*V+2*r+1 ≤ D p k (p+1) at h1
  have h2 := d_second_ge_six_first p k hp hk hkp
  have h3 := d_target_mono p k (p+2) (p+3) hk hkp (by omega) (by omega)
  have h4 := d_target_mono p k (p+2) (p+4) hk hkp (by omega) (by omega)
  have h5 := d_target_mono p k (p+2) (p+5) hk hkp (by omega) (by omega)
  change H+K+7*V+2*r+1 ≤ _ ∧ 4*H+3*K+4*V+3*r ≤ _ ∧ 6*H+3*K+V+r ≤ _ ∧ 4*H+K ≤ _ ∧ H ≤ _
  exact ⟨h1,by linarith only [h1,h2,hH,hK,hV,hr],by linarith only [h1,h2,h3,hK,hV,hr],
    by linarith only [h1,h2,h4,hH,hK,hV,hr],by linarith only [h1,h2,h5,hH,hK,hV,hr]⟩

/-- The full Goodman coefficient inequality for degree p+5 and valence p≥6. -/
theorem polynomial_degree_p_add_five_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree = p+5) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
  let K := hornerMoment (jetPrefix (jetPrefix b)) p
  let V := hornerSecondMoment b p
  let W := hornerMoment b p
  let M := hornerMass b p
  obtain ⟨hM,hW⟩ := horner_majorants_sum b p
  have hV := horner_second_moment_sum b p
  have hH := triple_prefix_horner_moment b p
  have hK := double_prefix_horner_moment b p
  have hb0 : b 0 = 0 := by simp [b,h0]
  rw [Finset.sum_range_succ'] at hM hW hV hK hH
  simp only [hb0,mul_zero,add_zero] at hM hW hV hK hH
  have hlin (g a c e f : ℝ) : g*H+a*K+c*V+e*W+f*M =
      ∑ j ∈ Finset.range p,
      (g*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))/24)+
       a*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))/6)+
       c*(((p : ℝ)-((j+1 : ℕ) : ℝ))*((p : ℝ)+1-((j+1 : ℕ) : ℝ))/2)+e*((p : ℝ)+1-((j+1 : ℕ) : ℝ))+f)*b (j+1) := by
    dsimp only [H,K,V,W,M]
    rw [hH,hK,hV,hW,hM,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr := five_pair_block_rows b p (by omega)
  change pairBlockEnvelope p 3 b (p+1) = H+K+7*V+2*W+M ∧
    pairBlockEnvelope p 3 b (p+2) = 4*H+3*K+4*V+3*W ∧
    pairBlockEnvelope p 3 b (p+3) = 6*H+3*K+V+W ∧
    pairBlockEnvelope p 3 b (p+4) = 4*H+K ∧ pairBlockEnvelope p 3 b (p+5) = H at hr
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P p 3 (by omega) hder hv n (by omega)
  change ‖P.coeff n‖ ≤ pairBlockEnvelope p 3 b n at h
  by_cases h1 : n = p+1
  · subst n
    apply h.trans
    rw [hr.1,show H+K+7*V+2*W+M = 1*H+1*K+7*V+2*W+1*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (five_pair_weight_rows p (j+1) hp (by omega) hjp).1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h2 : n = p+2
  · subst n
    apply h.trans
    rw [hr.2.1,show 4*H+3*K+4*V+3*W = 4*H+3*K+4*V+3*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (five_pair_weight_rows p (j+1) hp (by omega) hjp).2.1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h3 : n = p+3
  · subst n
    apply h.trans
    rw [hr.2.2.1,show 6*H+3*K+V+W = 6*H+3*K+1*V+1*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (five_pair_weight_rows p (j+1) hp (by omega) hjp).2.2.1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h4 : n = p+4
  · subst n
    apply h.trans
    rw [hr.2.2.2.1,show 4*H+K = 4*H+1*K+0*V+0*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (five_pair_weight_rows p (j+1) hp (by omega) hjp).2.2.2.1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h5 : n = p+5
  · subst n
    apply h.trans
    rw [hr.2.2.2.2,show H = 1*H+0*K+0*V+0*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (five_pair_weight_rows p (j+1) hp (by omega) hjp).2.2.2.2
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  have hz : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hz,norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n (by have h := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

/-- All normalized p-valent polynomial rows up to degree p+5 for p≥6. -/
theorem polynomial_degree_le_p_add_five_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+5) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases h : P.natDegree = p+5
  · exact polynomial_degree_p_add_five_goodman P p hp h h0 hv n hn
  · exact polynomial_degree_le_p_add_four_goodman P p (by omega) (by omega) h0 hv n hn

/-- Any strict violation at p≥6 must have degree at least p+6. -/
theorem polynomial_counterexample_degree_six_lower (P : Polynomial ℂ) (p n : ℕ) (hp : 6 ≤ p)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+6 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_five_goodman P p hp (by omega) h0 hv n hn)) hbad

/-- Polynomial weights suggested by the six-exterior paired-block envelope. -/
def sixPairWeight (R : ℝ) (i : ℕ) : ℝ :=
  match i with
  | 1 => R^5/120 + R^4/8 + 73*R^3/24 - R^2/8 + 79*R/20 - 1
  | 2 => R^5/24 + 7*R^4/12 + 103*R^3/24 + 77*R^2/12 + 11*R/3
  | 3 => R^5/12 + 13*R^4/12 + 21*R^3/4 + 107*R^2/12 + 14*R/3
  | 4 => R^5/12 + R^4 + 49*R^3/12 + 13*R^2/2 + 10*R/3
  | 5 => R^5/24 + 11*R^4/24 + 41*R^3/24 + 61*R^2/24 + 5*R/4
  | 6 => R^5/120 + R^4/12 + 7*R^3/24 + 5*R^2/12 + R/5
  | _ => 0

/-- Sixth binomial coefficient via the previously certified fifth coefficient. -/
theorem choose_six_real (n : ℕ) (hn : 6 ≤ n) :
    720*(n.choose 6 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3)*((n : ℝ)-4)*((n : ℝ)-5) := by
  have hs : (n.choose 6 : ℝ)*6 = (n.choose 5 : ℝ)*((n : ℝ)-5) := by
    have he : (n.choose 6 : ℝ)*((5+1 : ℕ) : ℝ) = (n.choose 5 : ℝ)*((n-5 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n 5
    rw [Nat.cast_sub (by omega : 5 ≤ n)] at he
    norm_num at he
    exact he
  have h5 := choose_five_real n (by omega)
  have hh := congrArg (fun a : ℝ => a*((n : ℝ)-5)) h5
  nlinarith only [hs,hh]

set_option maxHeartbeats 2000000 in
/-- Uniform first-row comparison for the six-factor weight polynomial at p≥10. -/
theorem d_first_ge_six_pair_weight (p k r : ℕ) (hp : 10 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) :
    sixPairWeight (r : ℝ) 1 ≤ D p k (p+1) := by
  let R : ℝ := r
  have hr1 : 1 ≤ r := by omega
  have hR : 0 < R := by dsimp only [R]; exact_mod_cast (show 0 < r by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrel := d_first_choose_previous p k r hk hkp hr
  change R*D p k (p+1) = _ at hrel
  change sixPairWeight R 1 ≤ D p k (p+1)
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [hrel]
  by_cases hsmall : r ≤ 7
  · have hC : ((21 : ℕ).choose (r-1) : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (r-1) (show 21 ≤ 2*p+1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    have hkmin : (11 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 11 ≤ r+k by omega)
    dsimp only [R]
    interval_cases r <;> norm_num [sixPairWeight,Nat.choose] at hmul hkmin ⊢ <;> linarith only [hmul,hkmin]
  have hR8 : (8 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast (show 8 ≤ r by omega)
  have hc : ∀ j : ℕ, 6 ≤ j → j ≤ p → (2*p+1).choose 6 ≤ (2*p+1).choose j := by
    intro j hj hjp
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j+1 = 6
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hC : ((2*r+1).choose 6 : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose 6 (show 2*r+1 ≤ 2*p+1 by omega)).trans (hc (r-1) (by omega) (by omega))
  have hmul := mul_le_mul hk' hC (by positivity : 0 ≤ ((2*r+1).choose 6 : ℝ)) (by positivity : 0 ≤ (k : ℝ))
  have hpoly := choose_six_real (2*r+1) (by omega)
  push_cast at hpoly
  change 720*((2*r+1).choose 6 : ℝ) = (2*R+1)*(2*R+1-1)*(2*R+1-2)*(2*R+1-3)*(2*R+1-4)*(2*R+1-5) at hpoly
  have hdiff : 0 ≤ 122*(R-8)^6+5190*(R-8)^5+89090*(R-8)^4+778410*(R-8)^3+3545348*(R-8)^2+7422960*(R-8)+4199040 := by
    have ht : 0 ≤ R-8 := sub_nonneg.mpr hR8
    positivity
  change R*(R^5/120 + R^4/8 + 73*R^3/24 - R^2/8 + 79*R/20 - 1) ≤ _
  have hgap : R*(R^5/120 + R^4/8 + 73*R^3/24 - R^2/8 + 79*R/20 - 1) ≤
      2*((2*r+1).choose 6 : ℝ) := by
    nlinarith only [hpoly,hdiff]
  exact hgap.trans (by linarith only [hmul])

/-- The second target row is at least ten times the first at valence ten or higher. -/
theorem d_second_ge_ten_first (p k : ℕ) (hp : 10 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    10*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (10 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hpos : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : 10*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ 2*(p : ℝ)-8 by linarith only [hp']),
      mul_nonneg (show 0 ≤ 2*(p : ℝ)-19 by linarith only [hp']) (show 0 ≤ 2*(p : ℝ)+2 by positivity)]
  have he := d_target_step_identity p k (p+1) hk hkp (by omega)
  push_cast at he
  have hh := mul_le_mul_of_nonneg_right hratio (d_nonneg p k (p+1) hkp (by omega))
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [he,hh,ht]

set_option maxHeartbeats 2000000 in
/-- Every later six-factor weight is at most ten times its first-row weight. -/
theorem six_pair_weight_le_ten_first (R : ℝ) (hR : 1 ≤ R) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 6) :
    sixPairWeight R i ≤ 10*sixPairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  interval_cases i
  · have h : 0 ≤ 5*(R-1)^5+105*(R-1)^4+3505*(R-1)^3+9015*(R-1)^2+12210*(R-1)^1+5400 := by positivity
    norm_num [sixPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 20*(R-1)^4+3100*(R-1)^3+7960*(R-1)^2+10880*(R-1)^1+4800 := by positivity
    norm_num [sixPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 30*(R-1)^4+3280*(R-1)^3+8730*(R-1)^2+12080*(R-1)^1+5400 := by positivity
    norm_num [sixPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 5*(R-1)^5+120*(R-1)^4+3875*(R-1)^3+10500*(R-1)^2+14420*(R-1)^1+6480 := by positivity
    norm_num [sixPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 9*(R-1)^5+185*(R-1)^4+4265*(R-1)^3+11575*(R-1)^2+15766*(R-1)^1+7080 := by positivity
    norm_num [sixPairWeight]
    nlinarith only [h]

/-- Uniform domination of all six polynomial weights; the envelope identity is a separate obligation. -/
theorem six_pair_weight_rows_uniform (p k i : ℕ) (hp : 10 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 6) :
    sixPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  have hcast : ((p+1-k : ℕ) : ℝ) = (p : ℝ)+1-k := by
    rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
  have h1 := d_first_ge_six_pair_weight p k (p+1-k) hp hk hkp (by omega)
  rw [hcast] at h1
  by_cases h : i = 1
  · subst i
    exact h1
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have h2 := six_pair_weight_le_ten_first ((p : ℝ)+1-k) (by linarith only [hkp']) i (by omega) hi'
  have h3 := d_second_ge_ten_first p k hp hk hkp
  have h4 := d_target_mono p k (p+2) (p+i) hk hkp (by omega) (by omega)
  linarith only [h1,h2,h3,h4]

/-- Fifth rising moment of the initial coefficient jet. -/
theorem quadruple_prefix_horner_moment (b : ℕ → ℝ) (p : ℕ) :
    hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p =
      ∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)/120)*b j := by
  induction p with
  | zero => norm_num [hornerMoment,jetPrefix]
  | succ p ih =>
    have hM : hornerMass (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) (p+1) =
        hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) (p+1) :=
      (prefix_horner_moments (jetPrefix (jetPrefix (jetPrefix b))) (p+1)).1
    rw [hornerMoment,ih,hM,triple_prefix_horner_moment,
      Finset.sum_range_succ (f := fun j : ℕ => ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)/24)*b j) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)*(((p+1 : ℕ) : ℝ)+5-j)/120)*b j) (n := p+1)]
    have he : (∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)*((p : ℝ)+4-j)*((p : ℝ)+5-j)/120)*b j) +
        (∑ j ∈ Finset.range (p+1), ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)/24)*b j) =
        ∑ j ∈ Finset.range (p+1), ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)*(((p+1 : ℕ) : ℝ)+4-j)*(((p+1 : ℕ) : ℝ)+5-j)/120)*b j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    push_cast at he ⊢
    linarith only [he]

set_option maxHeartbeats 4000000 in
/-- Six exterior factors, with the same paired base as the five-factor theorem. -/
theorem six_pair_block_rows (b : ℕ → ℝ) (p : ℕ) (hp : 3 ≤ p) :
    let M := hornerMass b p
    let W := hornerMoment b p
    let V := hornerSecondMoment b p
    let K := hornerMoment (jetPrefix (jetPrefix b)) p
    let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
    let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
    pairBlockEnvelope p 4 b (p+1) = J+H+15*K-17*V-10*W-M ∧
    pairBlockEnvelope p 4 b (p+2) = 5*J+4*H+11*K-6*V-5*W ∧
    pairBlockEnvelope p 4 b (p+3) = 10*J+6*H+5*K-V-W ∧
    pairBlockEnvelope p 4 b (p+4) = 10*J+4*H+K ∧
    pairBlockEnvelope p 4 b (p+5) = 5*J+H ∧
    pairBlockEnvelope p 4 b (p+6) = J := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, p = t+3 := ⟨p-3,by omega⟩
  subst p
  let v := jetPrefix b
  let a := jetPrefix v
  let c := jetPrefix a
  let w := jetPrefix c
  let M := hornerMass b (t+3)
  let W := hornerMoment b (t+3)
  let V := hornerSecondMoment b (t+3)
  let K := hornerMoment (jetPrefix (jetPrefix b)) (t+3)
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) (t+3)
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) (t+3)
  have hM : hornerMass v (t+3) = W := (prefix_horner_moments b (t+3)).1
  have hW : hornerMoment v (t+3) = V+W := (prefix_horner_moments b (t+3)).2
  have hV : hornerSecondMoment v (t+3) = K-V-W := by
    have hh := (prefix_horner_moments v (t+3)).2
    change K = hornerSecondMoment v (t+3)+hornerMoment v (t+3) at hh
    linarith only [hh,hW]
  have hstep (d : ℕ → ℝ) (j : ℕ) : jetPrefix d (j+1) = jetPrefix d j+d (j+1) := by
    simpa only [jetPrefix_eq_mass] using (show hornerMass d (j+1) = hornerMass d j+d (j+1) from rfl)
  have hv3 : v (t+3) = M := jetPrefix_eq_mass b (t+3)
  have ha3 : a (t+3) = W := by
    change jetPrefix v (t+3) = W
    rw [jetPrefix_eq_mass,hM]
  have hc3 : c (t+3) = V+W := by
    change jetPrefix (jetPrefix v) (t+3) = V+W
    rw [jetPrefix_eq_mass,(prefix_horner_moments v (t+3)).1,hW]
  have hw3 : w (t+3) = K := by
    change jetPrefix (jetPrefix (jetPrefix v)) (t+3) = K
    exact (jetPrefix_eq_mass (jetPrefix (jetPrefix v)) (t+3)).trans ((prefix_horner_moments (jetPrefix v) (t+3)).1)
  have ha2 : a (t+2) = W-M := by
    have hh := hstep v (t+2)
    change a (t+3) = a (t+2)+v (t+3) at hh
    linarith only [hh,ha3,hv3]
  have hc2 : c (t+2) = V := by
    have hh := hstep a (t+2)
    change c (t+3) = c (t+2)+a (t+3) at hh
    linarith only [hh,hc3,ha3]
  have hc1 : c (t+1) = V-W+M := by
    have hh := hstep a (t+1)
    change c (t+2) = c (t+1)+a (t+2) at hh
    linarith only [hh,hc2,ha2]
  have hw2 : w (t+2) = K-V-W := by
    have hh := hstep c (t+2)
    change w (t+3) = w (t+2)+c (t+3) at hh
    linarith only [hh,hw3,hc3]
  have hw1 : w (t+1) = K-2*V-W := by
    have hh := hstep c (t+1)
    change w (t+2) = w (t+1)+c (t+2) at hh
    linarith only [hh,hw2,hc2]
  have hw0 : w t = K-3*V-M := by
    have hh := hstep c t
    change w (t+1) = w t+c (t+1) at hh
    linarith only [hh,hw1,hc1]
  have hbase (j : ℕ) (hj : j ≤ t+3) : pairBlockBase (t+3) w j = w j := by
    rw [pairBlockBase,ite_eq_left hj]
  have hlow : pairBlockEnvelope (t+3) 3 v (t+3) = 8*K-12*V-6*W-M := by
    change ((pairBlockBase (t+3) w t+pairBlockBase (t+3) w (t+1))+(pairBlockBase (t+3) w (t+1)+pairBlockBase (t+3) w (t+2)))+
      ((pairBlockBase (t+3) w (t+1)+pairBlockBase (t+3) w (t+2))+(pairBlockBase (t+3) w (t+2)+pairBlockBase (t+3) w (t+3))) = _
    rw [hbase t (by omega),hbase (t+1) (by omega),hbase (t+2) (by omega),hbase (t+3) le_rfl,hw0,hw1,hw2,hw3]
    ring
  have hbase_hi (j : ℕ) (hj : t+5 < j) : pairBlockBase (t+3) w j = 0 := by
    rw [pairBlockBase,ite_eq_right (show ¬j ≤ t+3 by omega),ite_eq_right (show j ≠ t+3+1 by omega),ite_eq_right (show j ≠ t+3+2 by omega)]
  have hz : pairBlockEnvelope (t+3) 3 v (t+9) = 0 := by
    change ((pairBlockBase (t+3) w (t+6)+pairBlockBase (t+3) w (t+7))+(pairBlockBase (t+3) w (t+7)+pairBlockBase (t+3) w (t+8)))+
      ((pairBlockBase (t+3) w (t+7)+pairBlockBase (t+3) w (t+8))+(pairBlockBase (t+3) w (t+8)+pairBlockBase (t+3) w (t+9))) = 0
    norm_num [hbase_hi (t+6) (by omega),hbase_hi (t+7) (by omega),hbase_hi (t+8) (by omega),hbase_hi (t+9) (by omega)]
  obtain ⟨h1,h2,h3,h4,h5⟩ := five_pair_block_rows v (t+3) (by omega)
  change pairBlockEnvelope (t+3) 3 v (t+4) = J+H+7*hornerSecondMoment v (t+3)+2*hornerMoment v (t+3)+hornerMass v (t+3) at h1
  change pairBlockEnvelope (t+3) 3 v (t+5) = 4*J+3*H+4*hornerSecondMoment v (t+3)+3*hornerMoment v (t+3) at h2
  change pairBlockEnvelope (t+3) 3 v (t+6) = 6*J+3*H+hornerSecondMoment v (t+3)+hornerMoment v (t+3) at h3
  change pairBlockEnvelope (t+3) 3 v (t+7) = 4*J+H at h4
  change pairBlockEnvelope (t+3) 3 v (t+8) = J at h5
  rw [hM,hW,hV] at h1
  rw [hW,hV] at h2 h3
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change pairBlockEnvelope (t+3) 3 v (t+3)+pairBlockEnvelope (t+3) 3 v (t+4) = _
    rw [hlow,h1]
    ring
  · change pairBlockEnvelope (t+3) 3 v (t+4)+pairBlockEnvelope (t+3) 3 v (t+5) = _
    rw [h1,h2]
    ring
  · change pairBlockEnvelope (t+3) 3 v (t+5)+pairBlockEnvelope (t+3) 3 v (t+6) = _
    rw [h2,h3]
    ring
  · change pairBlockEnvelope (t+3) 3 v (t+6)+pairBlockEnvelope (t+3) 3 v (t+7) = _
    rw [h3,h4]
    ring
  · change pairBlockEnvelope (t+3) 3 v (t+7)+pairBlockEnvelope (t+3) 3 v (t+8) = _
    rw [h4,h5]
    ring
  · change pairBlockEnvelope (t+3) 3 v (t+8)+pairBlockEnvelope (t+3) 3 v (t+9) = _
    rw [h5,hz]
    ring

set_option maxHeartbeats 4000000 in
/-- Closed-form six-factor envelope on a normalized initial jet. -/
theorem six_pair_block_sum (b : ℕ → ℝ) (p : ℕ) (hp : 3 ≤ p) (hb : b 0 = 0)
    (i : ℕ) (hi : 0 < i) (hi' : i ≤ 6) :
    pairBlockEnvelope p 4 b (p+i) = ∑ j ∈ Finset.range p, sixPairWeight ((p : ℝ)+1-((j+1 : ℕ) : ℝ)) i * b (j+1) := by
  let M := hornerMass b p
  let W := hornerMoment b p
  let V := hornerSecondMoment b p
  let K := hornerMoment (jetPrefix (jetPrefix b)) p
  let H := hornerMoment (jetPrefix (jetPrefix (jetPrefix b))) p
  let J := hornerMoment (jetPrefix (jetPrefix (jetPrefix (jetPrefix b)))) p
  obtain ⟨hM,hW⟩ := horner_majorants_sum b p
  have hV := horner_second_moment_sum b p
  have hK := double_prefix_horner_moment b p
  have hH := triple_prefix_horner_moment b p
  have hJ := quadruple_prefix_horner_moment b p
  rw [Finset.sum_range_succ'] at hM hW hV hK hH hJ
  simp only [hb,mul_zero,add_zero] at hM hW hV hK hH hJ
  have hlin (a e c d f g : ℝ) : a*J+e*H+c*K+d*V+f*W+g*M =
      ∑ j ∈ Finset.range p, (a*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ))*((p : ℝ)+5-((j+1 : ℕ) : ℝ)))/120)+
      e*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))*((p : ℝ)+4-((j+1 : ℕ) : ℝ)))/24)+
      c*((((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ)))/6)+
      d*((((p : ℝ)-((j+1 : ℕ) : ℝ))*((p : ℝ)+1-((j+1 : ℕ) : ℝ)))/2)+f*((p : ℝ)+1-((j+1 : ℕ) : ℝ))+g)*b (j+1) := by
    dsimp only [J,H,K,V,W,M]
    rw [hJ,hH,hK,hV,hW,hM,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := six_pair_block_rows b p hp
  interval_cases i
  · change pairBlockEnvelope p 4 b (p+1) = J+H+15*K-17*V-10*W-M at h1
    rw [h1,show J+H+15*K-17*V-10*W-M = (1)*J+(1)*H+(15)*K+(-17)*V+(-10)*W+(-1)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sixPairWeight]
    ring
  · change pairBlockEnvelope p 4 b (p+2) = 5*J+4*H+11*K-6*V-5*W at h2
    rw [h2,show 5*J+4*H+11*K-6*V-5*W = (5)*J+(4)*H+(11)*K+(-6)*V+(-5)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sixPairWeight]
    ring
  · change pairBlockEnvelope p 4 b (p+3) = 10*J+6*H+5*K-V-W at h3
    rw [h3,show 10*J+6*H+5*K-V-W = (10)*J+(6)*H+(5)*K+(-1)*V+(-1)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sixPairWeight]
    ring
  · change pairBlockEnvelope p 4 b (p+4) = 10*J+4*H+K at h4
    rw [h4,show 10*J+4*H+K = (10)*J+(4)*H+(1)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sixPairWeight]
    ring
  · change pairBlockEnvelope p 4 b (p+5) = 5*J+H at h5
    rw [h5,show 5*J+H = (5)*J+(1)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sixPairWeight]
    ring
  · change pairBlockEnvelope p 4 b (p+6) = J at h6
    rw [h6,show J = (1)*J+(0)*H+(0)*K+(0)*V+(0)*W+(0)*M by ring,hlin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sixPairWeight]
    ring

/-- All normalized polynomial Goodman rows through degree p+6 at valence at least ten. -/
theorem polynomial_degree_le_p_add_six_goodman_large (P : Polynomial ℂ) (p : ℕ) (hp : 10 ≤ p)
    (hd : P.natDegree ≤ p+6) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+5
  · exact polynomial_degree_le_p_add_five_goodman P p (by omega) hsmall h0 hv n hn
  by_cases hnd : n ≤ p+6
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 4 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 4 b n at h
    have he : p+(n-p) = n := by omega
    have hs := six_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := six_pair_weight_rows_uniform p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

end Goodman
end
end
