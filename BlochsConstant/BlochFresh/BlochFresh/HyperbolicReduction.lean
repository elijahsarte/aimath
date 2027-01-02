module

public import BlochFresh.ContourInverse

@[expose] public section
open Set
open scoped ComplexConjugate
noncomputable section
namespace BlochFresh

/-- The compactly normalizable family used in quantitative Bloch estimates. -/
def BlochNormalized (f : ℂ → ℂ) : Prop :=
  Normalized f ∧ ∀ z ∈ unitDisk, (1 - ‖z‖^2) * ‖deriv f z‖ ≤ 1

/-- A disk chart, including its hyperbolic derivative identity. -/
def diskChart (a z : ℂ) : ℂ := (a + z) / (1 + conj a * z)

theorem diskChart_den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 + conj a * z ≠ 0 := by
  have h : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc
      ‖a‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg z)
      _ < 1 := by simpa using hz
  intro he
  have he' : conj a * z = -1 := by linear_combination he
  rw [he'] at h
  norm_num at h

theorem diskChart_weight {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖diskChart a z‖^2 =
      (1 - ‖a‖^2) * (1 - ‖z‖^2) / ‖1 + conj a * z‖^2 := by
  have hn := diskChart_den_ne ha hz
  have hpos : 0 < ‖1 + conj a * z‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  unfold diskChart
  rw [norm_div, div_pow]
  apply (eq_div_iff (ne_of_gt hpos)).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

theorem diskChart_maps {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskChart a z‖ < 1 := by
  have hA : 0 < 1 - ‖a‖^2 := by nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < 1+‖a‖ by positivity)]
  have hZ : 0 < 1 - ‖z‖^2 := by nlinarith [mul_pos (sub_pos.mpr hz) (show 0 < 1+‖z‖ by positivity)]
  have hD : 0 < ‖1 + conj a * z‖^2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (diskChart_den_ne ha hz))
  have h := diskChart_weight ha hz
  have hh := div_pos (mul_pos hA hZ) hD
  rw [← h] at hh
  by_contra! hbad
  have hbadprod := mul_nonneg (sub_nonneg.mpr hbad) (show 0 ≤ ‖diskChart a z‖+1 by positivity)
  linarith [show (‖diskChart a z‖-1)*(‖diskChart a z‖+1) = ‖diskChart a z‖^2-1 by ring]

theorem diskChart_hasDeriv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (diskChart a) ((1 - conj a * a) / (1 + conj a * z)^2) z := by
  have hnum : HasDerivAt (fun x : ℂ => a + x) 1 z := (hasDerivAt_id z).const_add a
  have hden : HasDerivAt (fun x : ℂ => 1 + conj a * x) (conj a) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj a)).const_add 1
  have he : (1 * (1 + conj a * z) - (a + z) * conj a) / (1 + conj a * z)^2 =
      (1 - conj a * a) / (1 + conj a * z)^2 := by ring
  have h := hnum.div hden (diskChart_den_ne ha hz)
  change HasDerivAt (diskChart a) ((1 * (1 + conj a * z) - (a + z) * conj a) / (1 + conj a * z)^2) z at h
  rw [he] at h
  exact h

theorem diskChart_deriv_weight {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    (1 - ‖z‖^2) * ‖deriv (diskChart a) z‖ = 1 - ‖diskChart a z‖^2 := by
  have hA : 0 ≤ 1 - ‖a‖^2 := by
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < 1+‖a‖ by positivity)]
  have hn : 1 - conj a * a = ((1 - ‖a‖^2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rw [(diskChart_hasDeriv ha hz).deriv, hn, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hA, diskChart_weight ha hz]
  ring

/-- Transfer an inverse disk through any holomorphic source chart and complex
    target similarity. No injectivity assumption on the chart is required. -/
theorem schlicht_transfer_similarity {f F T : ℂ → ℂ} {b d : ℂ} {r R : ℝ}
    (hT : DifferentiableOn ℂ T unitDisk) (hmT : MapsTo T unitDisk unitDisk)
    (he : ∀ z ∈ unitDisk, f (T z) = b + d * F z)
    (hd : d ≠ 0) (hr : 0 < r) (hle : r ≤ ‖d‖ * R) (hF : Schlicht F R) : Schlicht f r := by
  obtain ⟨_, c, g, hg, hm, hi⟩ := hF
  let A : ℂ → ℂ := fun w => (w - b) / d
  have hA : Differentiable ℂ A := by
    unfold A
    fun_prop
  have hmap : MapsTo A (Metric.ball (b+d*c) r) (Metric.ball c R) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have hEq : A w - c = (w-(b+d*c))/d := by
      dsimp [A]
      apply (eq_div_iff hd).mpr
      rw [sub_mul, div_mul_cancel₀ _ hd]
      ring
    rw [hEq, norm_div]
    apply (div_lt_iff₀ (norm_pos_iff.mpr hd)).mpr
    calc
      ‖w-(b+d*c)‖ < r := hw
      _ ≤ ‖d‖*R := hle
      _ = R*‖d‖ := mul_comm _ _
  refine ⟨hr, b+d*c, T ∘ g ∘ A, ?_, ?_, ?_⟩
  · exact hT.comp (hg.comp hA.differentiableOn hmap) (fun w hw => hm (hmap hw))
  · intro w hw
    exact hmT (hm (hmap hw))
  · intro w hw
    change f (T (g (A w))) = w
    rw [he _ (hm (hmap hw)), hi _ (hmap hw)]
    dsimp [A]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd]
    ring

/-- Recenter at an attained weighted derivative maximum. -/
theorem recenter_at_max {H : ℂ → ℂ} {a : ℂ} (ha : a ∈ unitDisk)
    (hH : DifferentiableOn ℂ H unitDisk) (hd : deriv H a ≠ 0)
    (hmax : ∀ z ∈ unitDisk, (1 - ‖z‖^2)*‖deriv H z‖ ≤
      (1 - ‖a‖^2)*‖deriv H a‖) :
    ∃ (F T : ℂ → ℂ) (d : ℂ), BlochNormalized F ∧
      DifferentiableOn ℂ T unitDisk ∧ MapsTo T unitDisk unitDisk ∧
      (∀ z ∈ unitDisk, H (T z) = H a + d*F z) ∧
      ‖d‖ = (1 - ‖a‖^2)*‖deriv H a‖ := by
  have ha' : ‖a‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using ha
  let T := diskChart a
  let d : ℂ := deriv H a * (1 - conj a * a)
  let F : ℂ → ℂ := fun z => (H (T z) - H a)/d
  have hA : 0 < 1 - ‖a‖^2 := by
    nlinarith [mul_pos (sub_pos.mpr ha') (show 0 < 1+‖a‖ by positivity)]
  have hnorm : ‖d‖ = (1 - ‖a‖^2)*‖deriv H a‖ := by
    have he : 1 - conj a*a = ((1 - ‖a‖^2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    dsimp [d]
    rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, mul_comm]
  have hd' : d ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hnorm]
    exact mul_pos hA (norm_pos_iff.mpr hd)
  have hm : MapsTo T unitDisk unitDisk := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hz
    simpa [T, unitDisk, Metric.mem_ball, dist_zero_right] using diskChart_maps ha' hz'
  have hTd : ∀ z ∈ unitDisk, HasDerivAt T (deriv T z) z := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hz
    exact (diskChart_hasDeriv ha' hz').differentiableAt.hasDerivAt
  have hdiff : ∀ z ∈ unitDisk, HasDerivAt F (deriv H (T z) * deriv T z / d) z := by
    intro z hz
    have h := ((hH _ (hm hz)).differentiableAt (Metric.isOpen_ball.mem_nhds (hm hz))).hasDerivAt
    exact ((h.comp z (hTd z hz)).sub_const (H a)).div_const d
  have h0 : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hT0 : T 0 = a := by simp [T, diskChart]
  have hD0 : deriv T 0 = 1 - conj a*a := by
    simpa [T] using (diskChart_hasDeriv ha' (by norm_num : ‖(0 : ℂ)‖ < 1)).deriv
  refine ⟨F,T,d,⟨⟨fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩, ?_⟩,
    fun z hz => (hTd z hz).differentiableAt.differentiableWithinAt, hm, ?_, hnorm⟩
  · change (H (T 0)-H a)/d = 0
    rw [hT0, sub_self, zero_div]
  · rw [(hdiff 0 h0).deriv, hT0, hD0]
    exact div_self hd'
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hz
    have hw : (1-‖z‖^2)*‖deriv T z‖ = 1-‖T z‖^2 := diskChart_deriv_weight ha' hz'
    rw [(hdiff z hz).deriv, norm_div, norm_mul]
    have hp : 0 < ‖d‖ := norm_pos_iff.mpr hd'
    calc
      (1-‖z‖^2)*(‖deriv H (T z)‖*‖deriv T z‖/‖d‖) =
          ((1-‖z‖^2)*‖deriv T z‖)*‖deriv H (T z)‖/‖d‖ := by ring
      _ ≤ 1 := by rw [hw]; apply (div_le_iff₀ hp).mpr; rw [one_mul, hnorm]; exact hmax _ (hm hz)
  · intro z _
    dsimp [F]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd']
    ring

/-- Dilation before recentering makes the weighted maximum attainable.
The loss in radius is arbitrarily small, so no loss remains in a strict
universal lower bound. This is the normalization bridge for finite covers. -/
theorem guaranteed_of_blochNormalized {L : ℝ}
    (hcert : ∀ F, BlochNormalized F → ∀ r, 0 < r → r < L → Schlicht F r) : Guaranteed L := by
  intro f hf r hr hrL
  have hL : 0 < L := lt_trans hr hrL
  obtain ⟨ρ,hρr,hρ1⟩ := exists_between (show r/L < 1 by
    exact (div_lt_iff₀ hL).mpr (by simpa using hrL))
  have hρ : 0 < ρ := lt_trans (div_pos hr hL) hρr
  let S : ℂ → ℂ := fun z => (ρ : ℂ)*z
  let H : ℂ → ℂ := fun z => f (S z)
  let K : Set ℂ := Metric.closedBall 0 1
  have hs : MapsTo S K unitDisk := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz
    change S z ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [S]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    calc
      ρ*‖z‖ ≤ ρ*1 := mul_le_mul_of_nonneg_left hz' hρ.le
      _ < 1 := by simpa using hρ1
  have hS : ∀ z, HasDerivAt S (ρ : ℂ) z := by
    intro z
    simpa [S] using (hasDerivAt_id z).const_mul (ρ : ℂ)
  have hD : ∀ z ∈ K, HasDerivAt H (deriv f (S z)*(ρ : ℂ)) z := by
    intro z hz
    exact ((hf.1 _ (hs hz)).differentiableAt (Metric.isOpen_ball.mem_nhds (hs hz))).hasDerivAt.comp z (hS z)
  have hsub : unitDisk ⊆ K := Metric.ball_subset_closedBall
  have hH : DifferentiableOn ℂ H unitDisk := fun z hz =>
    (hD z (hsub hz)).differentiableAt.differentiableWithinAt
  let W : ℂ → ℝ := fun z => (1-‖z‖^2)*‖deriv H z‖
  have hcont : ContinuousOn W K := by
    have hsc : Continuous S := by dsimp [S]; fun_prop
    have hdc : ContinuousOn (fun z => deriv f (S z)) K :=
      ((hf.1.deriv Metric.isOpen_ball).continuousOn).comp hsc.continuousOn hs
    have hdc' : ContinuousOn (fun z => deriv f (S z)*(ρ : ℂ)) K := hdc.mul continuousOn_const
    have hder : ContinuousOn (deriv H) K := hdc'.congr (fun z hz => (hD z hz).deriv)
    exact (continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul hder.norm
  have h0 : (0 : ℂ) ∈ K := by simp [K]
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨a,ha,hmax⟩ := hK.exists_isMaxOn ⟨0,h0⟩ hcont
  have hw0 : W 0 = ρ := by
    dsimp [W]
    rw [(hD 0 h0).deriv]
    simp [S,hf.2.2,Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hmax0 : ρ ≤ W a := by rw [← hw0]; exact hmax h0
  have ha' : ‖a‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using ha
  have hai : a ∈ unitDisk := by
    have hlt : ‖a‖ < 1 := by
      by_contra! hn
      have he : ‖a‖ = 1 := le_antisymm ha' hn
      have hzero : W a = 0 := by simp [W,he]
      linarith
    simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hlt
  have hne : deriv H a ≠ 0 := by
    intro he
    have hzero : W a = 0 := by simp [W,he]
    linarith
  obtain ⟨F,T,d,hF,hT,hm,he,hd⟩ := recenter_at_max hai hH hne
    (fun z hz => hmax (hsub hz))
  have hscale : ρ ≤ ‖d‖ := by rw [hd]; exact hmax0
  have hd0 : d ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hρ hscale)
  have hrρ : r/ρ < L := by
    apply (div_lt_iff₀ hρ).mpr
    have h := (div_lt_iff₀ hL).mp hρr
    simpa only [mul_comm ρ L] using h
  obtain ⟨R,hR1,hR2⟩ := exists_between hrρ
  have hRp : 0 < R := lt_trans (div_pos hr hρ) hR1
  have hrscale : r ≤ ‖d‖*R := by
    have h := (div_lt_iff₀ hρ).mp hR1
    calc
      r ≤ R*ρ := h.le
      _ ≤ R*‖d‖ := mul_le_mul_of_nonneg_left hscale hRp.le
      _ = ‖d‖*R := mul_comm _ _
  have hHdisk : Schlicht H r := schlicht_transfer_similarity hT hm he hd0 hr hrscale (hcert F hF R hRp hR2)
  exact schlicht_transfer_similarity (f := f) (F := H) (T := S) (b := 0) (d := 1) (R := r)
    (fun z _ => (hS z).differentiableAt.differentiableWithinAt) (fun z hz => hs (hsub hz))
    (fun z _ => by simp [H]) (by norm_num) hr (by simp) hHdisk

/-- Only the bounded-derivative family has to be covered by certificates.
The normalization and inverse-transfer theorems discharge the rest. -/
theorem guaranteed_of_restricted_cover {ι : Type*} (S : Finset ι)
    (region : ι → Set (ℂ → ℂ)) {R : ℝ}
    (cover : ∀ f, BlochNormalized f → ∃ i ∈ S, f ∈ region i)
    (cert : ∀ i ∈ S, ∀ f ∈ region i, Schlicht f R) : Guaranteed R := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  obtain ⟨i,hi,hfi⟩ := cover f hf
  exact schlicht_shrink (cert i hi f hfi) hr hlt.le

#print axioms guaranteed_of_blochNormalized
#print axioms guaranteed_of_restricted_cover
#print axioms diskChart_den_ne
#print axioms diskChart_maps
#print axioms diskChart_hasDeriv
#print axioms diskChart_weight
#print axioms diskChart_deriv_weight
#print axioms schlicht_transfer_similarity
#print axioms recenter_at_max
end BlochFresh
