module

public import Goodman.Global.ThreeNearDegree
public import Goodman.Global.PairBlockEnvelope
public import Goodman.Global.ThreeSparseTail

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Prefix summation gives the Horner mass. -/
theorem jetPrefix_eq_mass (b : ℕ → ℝ) (p : ℕ) : jetPrefix b p = hornerMass b p := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [jetPrefix,hornerMass,ih]

/-- First and second moments of a prefix sum. -/
theorem prefix_horner_moments (b : ℕ → ℝ) (p : ℕ) :
    hornerMass (jetPrefix b) p = hornerMoment b p ∧
    hornerMoment (jetPrefix b) p = hornerSecondMoment b p+hornerMoment b p := by
  induction p with
  | zero => simp [hornerMass,hornerMoment,hornerSecondMoment,jetPrefix]
  | succ p ih =>
    have hM : hornerMass (jetPrefix b) (p+1) = hornerMoment b (p+1) := by
      simp only [hornerMass,hornerMoment,ih.1,jetPrefix_eq_mass]
    refine ⟨hM,?_⟩
    simp only [hornerMoment,ih.2,hM,hornerSecondMoment]

/-- Cubic moment of two successive prefix sums. -/
theorem double_prefix_horner_moment (b : ℕ → ℝ) (p : ℕ) :
    hornerMoment (jetPrefix (jetPrefix b)) p =
      ∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)/6)*b j := by
  induction p with
  | zero => norm_num [hornerMoment,jetPrefix]
  | succ p ih =>
    have hM : hornerMass (jetPrefix (jetPrefix b)) (p+1) =
        hornerSecondMoment b (p+1)+hornerMoment b (p+1) :=
      (prefix_horner_moments (jetPrefix b) (p+1)).1.trans (prefix_horner_moments b (p+1)).2
    rw [hornerMoment,ih,hM,(horner_second_moment_sum b (p+1)),(horner_majorants_sum b (p+1)).2,
      Finset.sum_range_succ (f := fun j : ℕ => ((((p+1 : ℕ) : ℝ)-j)*(((p+1 : ℕ) : ℝ)+1-j)/2)*b j) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => (((p+1 : ℕ) : ℝ)+1-j)*b j) (n := p+1),
      Finset.sum_range_succ (f := fun j : ℕ => ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)/6)*b j) (n := p+1)]
    have he : (∑ j ∈ Finset.range (p+1), (((p : ℝ)+1-j)*((p : ℝ)+2-j)*((p : ℝ)+3-j)/6)*b j) +
        (∑ j ∈ Finset.range (p+1), ((((p+1 : ℕ) : ℝ)-j)*(((p+1 : ℕ) : ℝ)+1-j)/2)*b j) +
        (∑ j ∈ Finset.range (p+1), (((p+1 : ℕ) : ℝ)+1-j)*b j) =
        ∑ j ∈ Finset.range (p+1), ((((p+1 : ℕ) : ℝ)+1-j)*(((p+1 : ℕ) : ℝ)+2-j)*(((p+1 : ℕ) : ℝ)+3-j)/6)*b j := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    push_cast at he ⊢
    linarith only [he]

/-- The existing paired-block envelope with two extra exterior factors
    has four explicit rows expressed in its first three moments. -/
theorem four_pair_block_rows (b : ℕ → ℝ) (p : ℕ) (hp : 0 < p) :
    let M := hornerMass b p
    let W := hornerMoment b p
    let V := hornerSecondMoment b p
    let K := hornerMoment (jetPrefix (jetPrefix b)) p
    pairBlockEnvelope p 2 b (p+1) = K+V+4*W-M ∧
    pairBlockEnvelope p 2 b (p+2) = 3*K+2*V+3*W ∧
    pairBlockEnvelope p 2 b (p+3) = 3*K+V+W ∧
    pairBlockEnvelope p 2 b (p+4) = K := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let v := jetPrefix (jetPrefix b)
  have hvM : hornerMass v (t+1) = hornerSecondMoment b (t+1)+hornerMoment b (t+1) :=
    (prefix_horner_moments (jetPrefix b) (t+1)).1.trans (prefix_horner_moments b (t+1)).2
  have hv (j : ℕ) : v j = hornerMoment b j := by
    dsimp only [v]
    rw [jetPrefix_eq_mass,(prefix_horner_moments b j).1]
  have hvprev : v t = hornerMoment b (t+1)-hornerMass b (t+1) := by
    rw [hv]
    change hornerMoment b t = hornerMoment b t+hornerMass b (t+1)-hornerMass b (t+1)
    ring
  have hbase0 : pairBlockBase (t+1) v t = v t := by rw [pairBlockBase,ite_eq_left (show t ≤ t+1 by omega)]
  have hbase1 : pairBlockBase (t+1) v (t+1) = v (t+1) := by rw [pairBlockBase,ite_eq_left le_rfl]
  have hbase2 : pairBlockBase (t+1) v (t+2) = hornerMoment v (t+1)+hornerMass v (t+1) := by
    rw [pairBlockBase,ite_eq_right (show ¬t+2 ≤ t+1 by omega),ite_eq_left (show t+2 = t+1+1 by omega)]
  have hbase3 : pairBlockBase (t+1) v (t+3) = hornerMoment v (t+1) := by
    rw [pairBlockBase,ite_eq_right (show ¬t+3 ≤ t+1 by omega),ite_eq_right (show t+3 ≠ t+1+1 by omega),ite_eq_left (show t+3 = t+1+2 by omega)]
  have hbase4 : pairBlockBase (t+1) v (t+4) = 0 := by
    rw [pairBlockBase,ite_eq_right (show ¬t+4 ≤ t+1 by omega),ite_eq_right (show t+4 ≠ t+1+1 by omega),ite_eq_right (show t+4 ≠ t+1+2 by omega)]
  have hbase5 : pairBlockBase (t+1) v (t+5) = 0 := by
    rw [pairBlockBase,ite_eq_right (show ¬t+5 ≤ t+1 by omega),ite_eq_right (show t+5 ≠ t+1+1 by omega),ite_eq_right (show t+5 ≠ t+1+2 by omega)]
  change _ = hornerMoment v (t+1)+hornerSecondMoment b (t+1)+4*hornerMoment b (t+1)-hornerMass b (t+1) ∧ _ ∧ _ ∧ _
  constructor
  · change (pairBlockBase (t+1) v t+pairBlockBase (t+1) v (t+1))+(pairBlockBase (t+1) v (t+1)+pairBlockBase (t+1) v (t+2)) = _
    rw [hbase0,hbase1,hbase2,hvprev,hv (t+1),hvM]
    ring
  constructor
  · change (pairBlockBase (t+1) v (t+1)+pairBlockBase (t+1) v (t+2))+(pairBlockBase (t+1) v (t+2)+pairBlockBase (t+1) v (t+3)) = _
    rw [hbase1,hbase2,hbase3,hv,hvM]
    ring
  constructor
  · change (pairBlockBase (t+1) v (t+2)+pairBlockBase (t+1) v (t+3))+(pairBlockBase (t+1) v (t+3)+pairBlockBase (t+1) v (t+4)) = _
    rw [hbase2,hbase3,hbase4,hvM]
    ring
  · change (pairBlockBase (t+1) v (t+3)+pairBlockBase (t+1) v (t+4))+(pairBlockBase (t+1) v (t+4)+pairBlockBase (t+1) v (t+5)) = _
    rw [hbase3,hbase4,hbase5]
    ring

/-- First-row comparison with the four-factor paired-block weight. -/
theorem d_first_ge_four_pair_weight (p k r : ℕ) (hp : 4 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) :
    (r : ℝ)*((r : ℝ)+1)*((r : ℝ)+2)/6+(r : ℝ)*((r : ℝ)-1)/2+4*(r : ℝ)-1 ≤ D p k (p+1) := by
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr1 : 1 ≤ r := by omega
  have hrp : r ≤ p := by omega
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrp' : (r : ℝ) ≤ p := by exact_mod_cast hrp
  have hre : (r : ℝ)+k = (p : ℝ)+1 := by exact_mod_cast hr
  rw [d_first_binomial p k hk hkp,show p-k+1 = r by omega]
  apply (le_div_iff₀ (show 0 < (p : ℝ)+k+1 by linarith only [hp',hk'])).2
  by_cases hsmall : r ≤ 3
  · have hC : ((9 : ℕ).choose r : ℝ) ≤ ((2*p+1).choose r : ℝ) := by
      exact_mod_cast (Nat.choose_le_choose r (show 9 ≤ 2*p+1 by omega))
    have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    interval_cases r <;> norm_num [Nat.choose] at hre hmul ⊢ <;> nlinarith only [hmul,hp',hre]
  have hr4 : 4 ≤ r := by omega
  have hc : ∀ j : ℕ, 4 ≤ j → j ≤ p → (2*p+1).choose 4 ≤ (2*p+1).choose j := by
    intro j hj hjp
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j+1 = 4
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hC : ((2*p+1).choose 4 : ℝ) ≤ ((2*p+1).choose r : ℝ) := by exact_mod_cast hc r hr4 hrp
  have hstep (j : ℕ) (hj : j ≤ 2*p+1) : ((2*p+1).choose (j+1) : ℝ)*((j : ℝ)+1) =
      ((2*p+1).choose j : ℝ)*(2*(p : ℝ)+1-j) := by
    have he : ((2*p+1).choose (j+1) : ℝ)*((j+1 : ℕ) : ℝ) =
      ((2*p+1).choose j : ℝ)*((2*p+1-j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (2*p+1) j
    rw [Nat.cast_sub hj] at he
    push_cast at he
    exact he
  have h2 := hstep 1 (by omega)
  have h3 := hstep 2 (by omega)
  have h4 := hstep 3 (by omega)
  norm_num [Nat.choose_one_right] at h2 h3 h4
  have h23 := congrArg (fun x : ℝ => x*(2*(p : ℝ)-1)) h2
  have h3' : 6*((2*p+1).choose 3 : ℝ) = (2*(p : ℝ)+1)*(2*(p : ℝ))*(2*(p : ℝ)-1) := by
    nlinarith only [h23,h3]
  have h34 := congrArg (fun x : ℝ => x*(2*(p : ℝ)-2)) h3'
  let L := (2*(p : ℝ)+1)*(2*(p : ℝ))*(2*(p : ℝ)-1)/12
  have h4' : 2*((2*p+1).choose 4 : ℝ) = L*(2*(p : ℝ)-2) := by
    dsimp only [L]
    nlinarith only [h34,h4]
  let w := (r : ℝ)*((r : ℝ)+1)*((r : ℝ)+2)/6+(r : ℝ)*((r : ℝ)-1)/2+4*(r : ℝ)-1
  have hw0 : 0 ≤ w := by
    dsimp only [w]
    nlinarith only [mul_nonneg (show 0 ≤ (r : ℝ)-1 by linarith only [hr1']) (show 0 ≤ (r : ℝ) by positivity),
      show 0 ≤ (r : ℝ)*((r : ℝ)+1)*((r : ℝ)+2)/6 by positivity,hr1']
  have hw : w ≤ L := by
    have hmono : w ≤ (p : ℝ)*((p : ℝ)+1)*((p : ℝ)+2)/6+(p : ℝ)*((p : ℝ)-1)/2+4*(p : ℝ)-1 := by
      dsimp only [w]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hrp') (show 0 ≤ (p : ℝ)^2+(p : ℝ)*r+(r : ℝ)^2+6*((p : ℝ)+r)+23 by positivity)]
    dsimp only [L]
    nlinarith only [hmono,mul_nonneg (show 0 ≤ (p : ℝ)-4 by linarith only [hp']) (show 0 ≤ 3*(p : ℝ)^2+6*(p : ℝ) by positivity)]
  have hr4' : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hden : (p : ℝ)+k+1 ≤ 2*(p : ℝ)-2 := by linarith only [hre,hr4']
  have hleft := mul_le_mul hw hden (show 0 ≤ (p : ℝ)+k+1 by positivity) (hw0.trans hw)
  have hright := mul_le_mul hk' hC (by positivity : 0 ≤ ((2*p+1).choose 4 : ℝ)) (by positivity : 0 ≤ (k : ℝ))
  change w*((p : ℝ)+k+1) ≤ 2*(k : ℝ)*((2*p+1).choose r : ℝ)
  nlinarith only [hleft,hright,h4']
/-- The next target weight is at least three times the first for p≥4. -/
theorem d_second_ge_triple_first (p k : ℕ) (hp : 4 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    3*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hpos : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : 3*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ 2*(p : ℝ)-1 by linarith only [hp']),
      mul_nonneg (show 0 ≤ 2*(p : ℝ)-5 by linarith only [hp']) (show 0 ≤ 2*(p : ℝ)+2 by positivity)]
  have he := d_target_step_identity p k (p+1) hk hkp (by omega)
  push_cast at he
  have hh := mul_le_mul_of_nonneg_right hratio (d_nonneg p k (p+1) hkp (by omega))
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [he,hh,ht]

/-- All four paired-block weights are dominated by Goodman for p≥4. -/
theorem four_pair_weight_rows (p k : ℕ) (hp : 4 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    let r := (p : ℝ)+1-k
    let K := r*(r+1)*(r+2)/6
    let V := r*(r-1)/2
    K+V+4*r-1 ≤ D p k (p+1) ∧
    3*K+2*V+3*r ≤ D p k (p+2) ∧
    3*K+V+r ≤ D p k (p+3) ∧ K ≤ D p k (p+4) := by
  let r := (p : ℝ)+1-k
  let K := r*(r+1)*(r+2)/6
  let V := r*(r-1)/2
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hr : 1 ≤ r := by dsimp [r]; linarith only [hkp']
  have hV : 0 ≤ V := by dsimp [V]; exact div_nonneg (mul_nonneg (by linarith only [hr]) (by linarith only [hr])) (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcast : ((p+1-k : ℕ) : ℝ) = r := by
    dsimp only [r]
    rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
  have h1 := d_first_ge_four_pair_weight p k (p+1-k) hp hk hkp (by omega)
  rw [hcast] at h1
  change K+V+4*r-1 ≤ D p k (p+1) at h1
  have h2 := d_second_ge_triple_first p k hp hk hkp
  have h3 := d_target_mono p k (p+2) (p+3) hk hkp (by omega) (by omega)
  have h4 := d_target_mono p k (p+2) (p+4) hk hkp (by omega) (by omega)
  change K+V+4*r-1 ≤ _ ∧ 3*K+2*V+3*r ≤ _ ∧ 3*K+V+r ≤ _ ∧ K ≤ _
  exact ⟨h1,by linarith only [h1,h2,hV,hr],by linarith only [h1,h2,h3,hV,hr],by linarith only [h1,h2,h4,hV,hK,hr]⟩

/-- The full Goodman coefficient inequality for degree p+4 and valence p≥4. -/
theorem polynomial_degree_p_add_four_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 4 ≤ p)
    (hd : P.natDegree = p+4) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  let K := hornerMoment (jetPrefix (jetPrefix b)) p
  let V := hornerSecondMoment b p
  let W := hornerMoment b p
  let M := hornerMass b p
  obtain ⟨hM,hW⟩ := horner_majorants_sum b p
  have hV := horner_second_moment_sum b p
  have hK := double_prefix_horner_moment b p
  have hb0 : b 0 = 0 := by simp [b,h0]
  rw [Finset.sum_range_succ'] at hM hW hV hK
  simp only [hb0,mul_zero,add_zero] at hM hW hV hK
  have hlin (a c e f : ℝ) : a*K+c*V+e*W+f*M =
      ∑ j ∈ Finset.range p,
      (a*(((p : ℝ)+1-((j+1 : ℕ) : ℝ))*((p : ℝ)+2-((j+1 : ℕ) : ℝ))*((p : ℝ)+3-((j+1 : ℕ) : ℝ))/6)+
       c*(((p : ℝ)-((j+1 : ℕ) : ℝ))*((p : ℝ)+1-((j+1 : ℕ) : ℝ))/2)+e*((p : ℝ)+1-((j+1 : ℕ) : ℝ))+f)*b (j+1) := by
    dsimp only [K,V,W,M]
    rw [hK,hV,hW,hM,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr := four_pair_block_rows b p (by omega)
  change pairBlockEnvelope p 2 b (p+1) = K+V+4*W-M ∧
    pairBlockEnvelope p 2 b (p+2) = 3*K+2*V+3*W ∧
    pairBlockEnvelope p 2 b (p+3) = 3*K+V+W ∧ pairBlockEnvelope p 2 b (p+4) = K at hr
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P p 2 (by omega) hder hv n (by omega)
  change ‖P.coeff n‖ ≤ pairBlockEnvelope p 2 b n at h
  by_cases h1 : n = p+1
  · subst n
    apply h.trans
    rw [hr.1,show K+V+4*W-M = 1*K+1*V+4*W+(-1)*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (four_pair_weight_rows p (j+1) hp (by omega) hjp).1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h2 : n = p+2
  · subst n
    apply h.trans
    rw [hr.2.1,show 3*K+2*V+3*W = 3*K+2*V+3*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (four_pair_weight_rows p (j+1) hp (by omega) hjp).2.1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h3 : n = p+3
  · subst n
    apply h.trans
    rw [hr.2.2.1,show 3*K+V+W = 3*K+1*V+1*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (four_pair_weight_rows p (j+1) hp (by omega) hjp).2.2.1
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  by_cases h4 : n = p+4
  · subst n
    apply h.trans
    rw [hr.2.2.2,show K = 1*K+0*V+0*W+0*M by ring,hlin]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := (four_pair_weight_rows p (j+1) hp (by omega) hjp).2.2.2
    dsimp only [b]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [hw]
  have hz : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hz,norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n (by have h := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

/-- The resulting unrestricted polynomial degree range, for valence at least four. -/
theorem polynomial_degree_le_p_add_four_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 4 ≤ p)
    (hd : P.natDegree ≤ p+4) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases h : P.natDegree = p+4
  · exact polynomial_degree_p_add_four_goodman P p hp h h0 hv n hn
  · exact polynomial_degree_le_p_add_three_goodman P p (by omega) (by omega) h0 hv n hn

/-- A strict polynomial counterexample at valence p≥4 requires degree ≥p+5. -/
theorem polynomial_counterexample_degree_five_lower (P : Polynomial ℂ) (p n : ℕ) (hp : 4 ≤ p)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+5 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_four_goodman P p hp (by omega) h0 hv n hn)) hbad

end Goodman
end
end
