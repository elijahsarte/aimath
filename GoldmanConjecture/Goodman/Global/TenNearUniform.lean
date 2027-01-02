module

public import Goodman.Global.TenNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem choose_ten_real (n : ℕ) (hn : 10 ≤ n) :
    3628800*(n.choose 10 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3)*((n : ℝ)-4)*((n : ℝ)-5)*((n : ℝ)-6)*((n : ℝ)-7)*((n : ℝ)-8)*((n : ℝ)-9) := by
  have hs : (n.choose 10 : ℝ)*10 = (n.choose 9 : ℝ)*((n : ℝ)-9) := by
    have he : (n.choose 10 : ℝ)*((9+1 : ℕ) : ℝ) = (n.choose 9 : ℝ)*((n-9 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n 9
    rw [Nat.cast_sub (by omega : 9 ≤ n)] at he
    norm_num at he
    exact he
  have h9 := choose_nine_real n (by omega)
  have hh := congrArg (fun a : ℝ => a*((n : ℝ)-9)) h9
  nlinarith only [hs,hh]

set_option maxHeartbeats 8000000 in
theorem d_first_ge_ten_pair_weight (p k r : ℕ) (hp : 17 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) :
    tenPairWeight (r : ℝ) 1 ≤ D p k (p+1) := by
  let R : ℝ := r
  have hr1 : 1 ≤ r := by omega
  have hR : 0 < R := by dsimp only [R]; exact_mod_cast (show 0 < r by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrel := d_first_choose_previous p k r hk hkp hr
  change R*D p k (p+1) = _ at hrel
  change tenPairWeight R 1 ≤ D p k (p+1)
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [hrel]
  by_cases hsmall : r ≤ 17
  · have hC : ((35 : ℕ).choose (r-1) : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (r-1) (show 35 ≤ 2*p+1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    have hkmin : (18 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 18 ≤ r+k by omega)
    dsimp only [R]
    interval_cases r <;> norm_num [tenPairWeight,Nat.choose] at hmul hkmin ⊢ <;> linarith only [hmul,hkmin]
  have hR18 : (18 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast (show 18 ≤ r by omega)
  have hc : ∀ j : ℕ, 10 ≤ j → j ≤ p → (2*p+1).choose 10 ≤ (2*p+1).choose j := by
    intro j hj hjp
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j+1 = 10
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hC : ((2*r+1).choose 10 : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose 10 (show 2*r+1 ≤ 2*p+1 by omega)).trans (hc (r-1) (by omega) (by omega))
  have hmul := mul_le_mul hk' hC (by positivity : 0 ≤ ((2*r+1).choose 10 : ℝ)) (by positivity : 0 ≤ (k : ℝ))
  have hpoly := choose_ten_real (2*r+1) (by omega)
  push_cast at hpoly
  change 3628800*((2*r+1).choose 10 : ℝ) = (2*R+1)*(2*R+1-1)*(2*R+1-2)*(2*R+1-3)*(2*R+1-4)*(2*R+1-5)*(2*R+1-6)*(2*R+1-7)*(2*R+1-8)*(2*R+1-9) at hpoly
  have hdiff : 0 ≤ 74979477619200+491402853737280*(R-18)^1+229367143479888*(R-18)^2+49084589408600*(R-18)^3+6192841579700*(R-18)^4+505491753270*(R-18)^5+27641894574*(R-18)^6+1011925500*(R-18)^7+23904600*(R-18)^8+330550*(R-18)^9+2038*(R-18)^10 := by
    have ht : 0 ≤ R-18 := sub_nonneg.mpr hR18
    positivity
  have hgap : R*tenPairWeight R 1 ≤ 2*((2*r+1).choose 10 : ℝ) := by
    simp only [tenPairWeight]
    nlinarith only [hpoly,hdiff]
  exact hgap.trans (by linarith only [hmul])

set_option maxHeartbeats 12000000 in
theorem ten_pair_weight_small_distance (p k r i : ℕ) (hp : 17 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) (hrsmall : r ≤ 17) (hi : 2 ≤ i) (hi' : i ≤ 10) :
    tenPairWeight (r : ℝ) i ≤ 17*D p k (p+1) := by
  have hr1 : 1 ≤ r := by omega
  have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrel := d_first_choose_previous p k r hk hkp hr
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [show (r : ℝ)*(17*D p k (p+1)) = 17*((r : ℝ)*D p k (p+1)) by ring,hrel]
  have hC : ((35 : ℕ).choose (r-1) : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (r-1) (show 35 ≤ 2*p+1 by omega)
  have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
  have hkmin : (18 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 18 ≤ r+k by omega)
  interval_cases r <;> interval_cases i <;> norm_num [tenPairWeight,Nat.choose] at hmul hkmin ⊢ <;> linarith only [hmul,hkmin]

theorem d_second_ge_valence_first (p k : ℕ) (hp : 1 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    (p : ℝ)*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hpos : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : (p : ℝ)*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ (p : ℝ)+2 by positivity),hp']
  have he := d_target_step_identity p k (p+1) hk hkp (by omega)
  push_cast at he
  have hh := mul_le_mul_of_nonneg_right hratio (d_nonneg p k (p+1) hkp (by omega))
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [he,hh,ht]

set_option maxHeartbeats 8000000 in
theorem ten_pair_weight_le_distance_first (R : ℝ) (hR : 18 ≤ R) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 10) :
    tenPairWeight R i ≤ R*tenPairWeight R 1 := by
  have hx : 0 ≤ R-18 := sub_nonneg.mpr hR
  interval_cases i
  · have h : 0 ≤ 215822675335680+96359854844736*(R-18)^1+18894771593136*(R-18)^2+2129179608144*(R-18)^3+151293365936*(R-18)^4+6986265048*(R-18)^5+207817113*(R-18)^6+3802176*(R-18)^7+39174*(R-18)^8+216*(R-18)^9+1*(R-18)^10 := by positivity
    simp only [tenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 175347379791360+80166671101440*(R-18)^1+16018152806664*(R-18)^2+1831171833036*(R-18)^3+131439960602*(R-18)^4+6103842381*(R-18)^5+181652205*(R-18)^6+3303594*(R-18)^7+33648*(R-18)^8+189*(R-18)^9+1*(R-18)^10 := by positivity
    simp only [tenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 112212828645120+54368527115232*(R-18)^1+11338856899992*(R-18)^2+1336709674740*(R-18)^3+97898743718*(R-18)^4+4589720037*(R-18)^5+136195437*(R-18)^6+2429370*(R-18)^7+23892*(R-18)^8+141*(R-18)^9+1*(R-18)^10 := by positivity
    simp only [tenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 64907451463680+34605265115520*(R-18)^1+7676063418960*(R-18)^2+941597724780*(R-18)^3+70572974660*(R-18)^4+3334030371*(R-18)^5+97889169*(R-18)^6+1682190*(R-18)^7+15450*(R-18)^8+99*(R-18)^9+1*(R-18)^10 := by positivity
    simp only [tenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 76173492890880+38663635957920*(R-18)^1+8310070114632*(R-18)^2+997604817516*(R-18)^3+73625862554*(R-18)^4+3438834651*(R-18)^5+100091397*(R-18)^6+1707894*(R-18)^7+15576*(R-18)^8+99*(R-18)^9+1*(R-18)^10 := by positivity
    simp only [tenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 137980638069120+63644840137152*(R-18)^1+12785069061288*(R-18)^2+1463947391388*(R-18)^3+104785374266*(R-18)^4+4823376957*(R-18)^5+141011661*(R-18)^6+2483802*(R-18)^7+24144*(R-18)^8+141*(R-18)^9+1*(R-18)^10 := by positivity
    simp only [tenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 201222560689920+89505495878112*(R-18)^1+17473952092824*(R-18)^2+1958708998260*(R-18)^3+138268123622*(R-18)^4+6330489669*(R-18)^5+186132765*(R-18)^6+3350250*(R-18)^7+33828*(R-18)^8+189*(R-18)^9+1*(R-18)^10 := by positivity
    simp only [tenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 234709119469440+103282448012208*(R-18)^1+19987683846660*(R-18)^2+2225680146684*(R-18)^3+156456093023*(R-18)^4+7154760816*(R-18)^5+210982359*(R-18)^6+3830796*(R-18)^7+39237*(R-18)^8+216*(R-18)^9+1*(R-18)^10 := by positivity
    simp only [tenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 244172295037440+107193313643328*(R-18)^1+20704604408496*(R-18)^2+2302192167184*(R-18)^3+161695057040*(R-18)^4+7393438248*(R-18)^5+218217153*(R-18)^6+3971496*(R-18)^7+40830*(R-18)^8+224*(R-18)^9+1*(R-18)^10 := by positivity
    simp only [tenPairWeight]
    nlinarith only [h]

theorem ten_pair_weight_rows_uniform (p k i : ℕ) (hp : 14 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 10) :
    tenPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases hsmall : p ≤ 16
  · exact ten_pair_weight_rows_finite p k i hp hsmall hk hkp hi hi'
  let r := p+1-k
  have hr : r+k = p+1 := by dsimp only [r]; omega
  have hcast : (r : ℝ) = (p : ℝ)+1-k := by
    dsimp only [r]
    rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
  rw [← hcast]
  by_cases h : i = 1
  · subst i
    exact d_first_ge_ten_pair_weight p k r (by omega) hk hkp hr
  have hnon := d_nonneg p k (p+1) hkp (by omega)
  have hmono := d_target_mono p k (p+2) (p+i) hk hkp (by omega) (by omega)
  have hsecond := d_second_ge_valence_first p k (by omega) hk hkp
  by_cases hrs : r ≤ 17
  · have hs := ten_pair_weight_small_distance p k r i (by omega) hk hkp hr hrs (by omega) hi'
    have hp' : (17 : ℝ) ≤ p := by exact_mod_cast (show 17 ≤ p by omega)
    exact hs.trans ((mul_le_mul_of_nonneg_right hp' hnon).trans (hsecond.trans hmono))
  have hr' : (18 : ℝ) ≤ r := by exact_mod_cast (show 18 ≤ r by omega)
  have hrp : (r : ℝ) ≤ p := by exact_mod_cast (show r ≤ p by omega)
  have h1 := d_first_ge_ten_pair_weight p k r (by omega) hk hkp hr
  have h2 := ten_pair_weight_le_distance_first (r : ℝ) hr' i (by omega) hi'
  exact h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hrp hnon).trans (hsecond.trans hmono)))

theorem polynomial_degree_le_p_add_ten_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 14 ≤ p)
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
    have hw := ten_pair_weight_rows_uniform p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

theorem polynomial_counterexample_degree_eleven_lower (P : Polynomial ℂ) (p n : ℕ) (hp : 14 ≤ p)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+11 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_ten_goodman P p hp (by omega) h0 hv n hn)) hbad

end Goodman
end
end
