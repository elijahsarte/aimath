module

public import Goodman.Global.ElevenNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem choose_eleven_real (n : ℕ) (hn : 11 ≤ n) :
    39916800*(n.choose 11 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3)*((n : ℝ)-4)*((n : ℝ)-5)*((n : ℝ)-6)*((n : ℝ)-7)*((n : ℝ)-8)*((n : ℝ)-9)*((n : ℝ)-10) := by
  have hs : (n.choose 11 : ℝ)*11 = (n.choose 10 : ℝ)*((n : ℝ)-10) := by
    have he : (n.choose 11 : ℝ)*((10+1 : ℕ) : ℝ) = (n.choose 10 : ℝ)*((n-10 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n 10
    rw [Nat.cast_sub (by omega : 10 ≤ n)] at he
    norm_num at he
    exact he
  have hprev := choose_ten_real n (by omega)
  have hh := congrArg (fun a : ℝ => a*((n : ℝ)-10)) hprev
  nlinarith only [hs,hh]

theorem choose_twelve_real (n : ℕ) (hn : 12 ≤ n) :
    479001600*(n.choose 12 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3)*((n : ℝ)-4)*((n : ℝ)-5)*((n : ℝ)-6)*((n : ℝ)-7)*((n : ℝ)-8)*((n : ℝ)-9)*((n : ℝ)-10)*((n : ℝ)-11) := by
  have hs : (n.choose 12 : ℝ)*12 = (n.choose 11 : ℝ)*((n : ℝ)-11) := by
    have he : (n.choose 12 : ℝ)*((11+1 : ℕ) : ℝ) = (n.choose 11 : ℝ)*((n-11 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n 11
    rw [Nat.cast_sub (by omega : 11 ≤ n)] at he
    norm_num at he
    exact he
  have hprev := choose_eleven_real n (by omega)
  have hh := congrArg (fun a : ℝ => a*((n : ℝ)-11)) hprev
  nlinarith only [hs,hh]

set_option maxHeartbeats 8000000 in
theorem d_first_ge_eleven_pair_weight (p k r : ℕ) (hp : 19 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) :
    elevenPairWeight (r : ℝ) 1 ≤ D p k (p+1) := by
  let R : ℝ := r
  have hr1 : 1 ≤ r := by omega
  have hR : 0 < R := by dsimp only [R]; exact_mod_cast (show 0 < r by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrel := d_first_choose_previous p k r hk hkp hr
  change R*D p k (p+1) = _ at hrel
  change elevenPairWeight R 1 ≤ D p k (p+1)
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [hrel]
  by_cases hsmall : r ≤ 19
  · have hC : ((39 : ℕ).choose (r-1) : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (r-1) (show 39 ≤ 2*p+1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    have hkmin : (20 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 20 ≤ r+k by omega)
    dsimp only [R]
    interval_cases r <;> norm_num [elevenPairWeight,Nat.choose] at hmul hkmin ⊢ <;> linarith only [hmul,hkmin]
  have hR20 : (20 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast (show 20 ≤ r by omega)
  have hc : ∀ j : ℕ, 12 ≤ j → j ≤ p → (2*p+1).choose 12 ≤ (2*p+1).choose j := by
    intro j hj hjp
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j+1 = 12
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hC : ((2*r+1).choose 12 : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose 12 (show 2*r+1 ≤ 2*p+1 by omega)).trans (hc (r-1) (by omega) (by omega))
  have hmul := mul_le_mul hk' hC (by positivity : 0 ≤ ((2*r+1).choose 12 : ℝ)) (by positivity : 0 ≤ (k : ℝ))
  have hpoly := choose_twelve_real (2*r+1) (by omega)
  push_cast at hpoly
  change 479001600*((2*r+1).choose 12 : ℝ) = (2*R+1)*(2*R+1-1)*(2*R+1-2)*(2*R+1-3)*(2*R+1-4)*(2*R+1-5)*(2*R+1-6)*(2*R+1-7)*(2*R+1-8)*(2*R+1-9)*(2*R+1-10)*(2*R+1-11) at hpoly
  have hdiff : 0 ≤ 3889580792993280000+3540925196428608000*(R-20)^1+1294389748343335680*(R-20)^2+268601083516200864*(R-20)^3+36242888895540272*(R-20)^4+3398616922368360*(R-20)^5+229003168340980*(R-20)^6+11229254964972*(R-20)^7+399017453736*(R-20)^8+10042193040*(R-20)^9+170162740*(R-20)^10+1744764*(R-20)^11+8192*(R-20)^12 := by
    have ht : 0 ≤ R-20 := sub_nonneg.mpr hR20
    positivity
  have hgap : R*elevenPairWeight R 1 ≤ 2*((2*r+1).choose 12 : ℝ) := by
    simp only [elevenPairWeight]
    nlinarith only [hpoly,hdiff]
  exact hgap.trans (by linarith only [hmul])

set_option maxHeartbeats 12000000 in
theorem eleven_pair_weight_small_distance (p k r i : ℕ) (hp : 19 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) (hrsmall : r ≤ 19) (hi : 2 ≤ i) (hi' : i ≤ 11) :
    elevenPairWeight (r : ℝ) i ≤ 19*D p k (p+1) := by
  have hr1 : 1 ≤ r := by omega
  have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrel := d_first_choose_previous p k r hk hkp hr
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [show (r : ℝ)*(19*D p k (p+1)) = 19*((r : ℝ)*D p k (p+1)) by ring,hrel]
  have hC : ((39 : ℕ).choose (r-1) : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (r-1) (show 39 ≤ 2*p+1 by omega)
  have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
  have hkmin : (20 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 20 ≤ r+k by omega)
  interval_cases r <;> interval_cases i <;> norm_num [elevenPairWeight,Nat.choose] at hmul hkmin ⊢ <;> linarith only [hmul,hkmin]

set_option maxHeartbeats 8000000 in
theorem eleven_pair_weight_le_distance_first (R : ℝ) (hR : 20 ≤ R) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 11) :
    elevenPairWeight R i ≤ R*elevenPairWeight R 1 := by
  have hx : 0 ≤ R-20 := sub_nonneg.mpr hR
  interval_cases i
  · have h : 0 ≤ 25110959494118400+11242554159078720*(R-20)^1+2242783507379760*(R-20)^2+261854244912056*(R-20)^3+19742229741200*(R-20)^4+998858599850*(R-20)^5+34058852625*(R-20)^6+762435693*(R-20)^7+10486950*(R-20)^8+77680*(R-20)^9+265*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 21500654522457600+9810902130439680*(R-20)^1+1987684682841360*(R-20)^2+234934994628876*(R-20)^3+17877437541580*(R-20)^4+910161121085*(R-20)^5+31122896910*(R-20)^6+695635923*(R-20)^7+9487920*(R-20)^8+68835*(R-20)^9+230*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 14858875621094400+7118812344813120*(R-20)^1+1497160996392240*(R-20)^2+182016000354216*(R-20)^3+14133708230200*(R-20)^4+728688238550*(R-20)^5+25019854755*(R-20)^6+555094533*(R-20)^7+7369050*(R-20)^8+49980*(R-20)^9+155*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 7778507842425600+4203093345900480*(R-20)^1+957540339535680*(R-20)^2+122917226283936*(R-20)^3+9892940356780*(R-20)^4+520416769760*(R-20)^5+17933315505*(R-20)^6+390247113*(R-20)^7+4862370*(R-20)^8+27510*(R-20)^9+65*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 5465323973491200+3202653532806720*(R-20)^1+763515093662928*(R-20)^2+100705174993416*(R-20)^3+8231478738880*(R-20)^4+435619302110*(R-20)^5+14944893999*(R-20)^6+318506133*(R-20)^7+3740970*(R-20)^8+17220*(R-20)^9+23*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 10144601030592000+5066442707486400*(R-20)^1+1096474023052560*(R-20)^2+135840619227936*(R-20)^3+10657240308160*(R-20)^4+550141796420*(R-20)^5+18690704025*(R-20)^6+402370113*(R-20)^7+4971990*(R-20)^8+27930*(R-20)^9+65*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 18156098382912000+8323137184795200*(R-20)^1+1690906391701200*(R-20)^2+199997715377736*(R-20)^3+15191774700640*(R-20)^4+769453653590*(R-20)^5+26041870995*(R-20)^6+571009413*(R-20)^7+7506210*(R-20)^8+50460*(R-20)^9+155*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 24354306238752000+10860494110480800*(R-20)^1+2157405638102280*(R-20)^2+250722292420956*(R-20)^3+18804196087510*(R-20)^4+945516215195*(R-20)^5+31989201090*(R-20)^6+708500343*(R-20)^7+9588090*(R-20)^8+69105*(R-20)^9+230*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 27106844026752000+11992328760700800*(R-20)^1+2366453325905280*(R-20)^2+273560534935656*(R-20)^3+20438551767740*(R-20)^4+1025567723690*(R-20)^5+34707044505*(R-20)^6+771656493*(R-20)^7+10549410*(R-20)^8+77760*(R-20)^9+265*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 27786071888064000+12272606509538880*(R-20)^1+2418408672676704*(R-20)^2+279258029927996*(R-20)^3+20847871497200*(R-20)^4+1045697554145*(R-20)^5+35393338722*(R-20)^6+787673403*(R-20)^7+10794300*(R-20)^8+79975*(R-20)^9+274*(R-20)^10+1*(R-20)^11 := by positivity
    simp only [elevenPairWeight]
    nlinarith only [h]

theorem eleven_pair_weight_rows_uniform (p k i : ℕ) (hp : 16 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 11) :
    elevenPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases hsmall : p ≤ 18
  · exact eleven_pair_weight_rows_finite p k i hp hsmall hk hkp hi hi'
  let r := p+1-k
  have hr : r+k = p+1 := by dsimp only [r]; omega
  have hcast : (r : ℝ) = (p : ℝ)+1-k := by
    dsimp only [r]
    rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
  rw [← hcast]
  by_cases h : i = 1
  · subst i
    exact d_first_ge_eleven_pair_weight p k r (by omega) hk hkp hr
  have hnon := d_nonneg p k (p+1) hkp (by omega)
  have hmono := d_target_mono p k (p+2) (p+i) hk hkp (by omega) (by omega)
  have hsecond := d_second_ge_valence_first p k (by omega) hk hkp
  by_cases hrs : r ≤ 19
  · have hs := eleven_pair_weight_small_distance p k r i (by omega) hk hkp hr hrs (by omega) hi'
    have hp' : (19 : ℝ) ≤ p := by exact_mod_cast (show 19 ≤ p by omega)
    exact hs.trans ((mul_le_mul_of_nonneg_right hp' hnon).trans (hsecond.trans hmono))
  have hr' : (20 : ℝ) ≤ r := by exact_mod_cast (show 20 ≤ r by omega)
  have hrp : (r : ℝ) ≤ p := by exact_mod_cast (show r ≤ p by omega)
  have h1 := d_first_ge_eleven_pair_weight p k r (by omega) hk hkp hr
  have h2 := eleven_pair_weight_le_distance_first (r : ℝ) hr' i (by omega) hi'
  exact h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hrp hnon).trans (hsecond.trans hmono)))

theorem polynomial_degree_le_p_add_eleven_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 16 ≤ p)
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
    have hw := eleven_pair_weight_rows_uniform p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

theorem polynomial_counterexample_degree_twelve_lower (P : Polynomial ℂ) (p n : ℕ) (hp : 16 ≤ p)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+12 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_eleven_goodman P p hp (by omega) h0 hv n hn)) hbad

end Goodman
end
end
