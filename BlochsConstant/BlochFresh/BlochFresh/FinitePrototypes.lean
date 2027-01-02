module

public import BlochFresh.CauchyCertificates

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- Compact disks have finite nets with centers inside the disk. -/
theorem finite_disk_net (s η : ℝ) (hη : 0 < η) :
    ∃ S : Finset ℂ, (∀ w ∈ S, w ∈ Metric.closedBall (0 : ℂ) s) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) s, ∃ w ∈ S, ‖z-w‖ ≤ η := by
  classical
  let K := Metric.closedBall (0 : ℂ) s
  let V : K → Set ℂ := fun w => Metric.ball w.val η
  have hcover : K ⊆ ⋃ w, V w := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩, Metric.mem_ball_self hη⟩
  obtain ⟨S,hS⟩ := (isCompact_closedBall (0 : ℂ) s).elim_finite_subcover V
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨S.image Subtype.val, ?_, ?_⟩
  · intro w hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    exact v.property
  · intro z hz
    have hh := hS hz
    simp only [Set.mem_iUnion] at hh
    obtain ⟨v,hv,hzv⟩ := hh
    refine ⟨v.val,Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    exact (show ‖z-v.val‖ < η by simpa [V, Metric.mem_ball, dist_eq_norm] using hzv).le

/-- Every normalized map has a uniform value bound on a smaller disk. -/
theorem normalized_value_bound {f : ℂ → ℂ} (hf : BlochNormalized f)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) s) : ‖f z‖ ≤ s/(1-s^2) := by
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) s := Metric.mem_closedBall_self hs
  have h : ‖f z‖ ≤ (1/(1-s^2))*‖z‖ := by
    simpa only [hf.1.2.1, sub_zero] using normalized_secant_bound hf hs hs1 hz h0
  have hzs : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have hp : 0 < 1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hs1) (show 0 < 1+s by linarith)]
  calc
    ‖f z‖ ≤ (1/(1-s^2))*‖z‖ := h
    _ ≤ (1/(1-s^2))*s := mul_le_mul_of_nonneg_left hzs (div_nonneg (by norm_num) hp.le)
    _ = s/(1-s^2) := by ring

/-- A finite family of actual normalized prototypes covers the family in the
    uniform norm on any fixed smaller disk, at any positive resolution.
    Signatures quantize the values at a finite source net. This is an
    existential finite-net theorem, not a claim of an enumerated cover. -/
theorem normalized_finite_prototypes {s ε : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (hε : 0 < ε) : ∃ P : Finset (ℂ → ℂ),
      (∀ p ∈ P, BlochNormalized p) ∧ ∀ f, BlochNormalized f →
        ∃ p ∈ P, ∀ z ∈ Metric.closedBall (0 : ℂ) s, ‖p z-f z‖ ≤ ε := by
  classical
  let M : ℝ := 1/(1-s^2)
  have hM : 0 ≤ M := by
    dsimp [M]
    apply div_nonneg (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) (show 0 ≤ 1+s by linarith)]
  let η : ℝ := ε/(8*(M+1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨S,hS,hnet⟩ := finite_disk_net s η hη
  obtain ⟨T,_,hT⟩ := finite_disk_net (s/(1-s^2)) (ε/4) (by positivity)
  have hcode : ∀ f, BlochNormalized f → ∃ c : ↥S → ↥T,
      ∀ w : ↥S, ‖f w.val-(c w).val‖ ≤ ε/4 := by
    intro f hf
    have h : ∀ w : ↥S, ∃ v : ↥T, ‖f w.val-v.val‖ ≤ ε/4 := by
      intro w
      have hfw : f w.val ∈ Metric.closedBall (0 : ℂ) (s/(1-s^2)) := by
        simpa [Metric.mem_closedBall,dist_zero_right] using normalized_value_bound hf hs hs1 (hS _ w.property)
      obtain ⟨v,hv,herr⟩ := hT _ hfw
      exact ⟨⟨v,hv⟩,herr⟩
    exact ⟨fun w => Classical.choose (h w), fun w => Classical.choose_spec (h w)⟩
  let Good := fun c : ↥S → ↥T =>
    ∃ f, BlochNormalized f ∧ ∀ w : ↥S, ‖f w.val-(c w).val‖ ≤ ε/4
  let C : Finset (↥S → ↥T) := Finset.univ.filter Good
  let rep : (↥S → ↥T) → (ℂ → ℂ) :=
    fun c => if h : Good c then Classical.choose h else id
  have hrep : ∀ c ∈ C, BlochNormalized (rep c) ∧
      ∀ w : ↥S, ‖rep c w.val-(c w).val‖ ≤ ε/4 := by
    intro c hc
    have hg : Good c := (Finset.mem_filter.mp hc).2
    simpa only [rep,dite_eq_left hg] using Classical.choose_spec hg
  refine ⟨C.image rep, ?_, ?_⟩
  · intro p hp
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
    exact (hrep c hc).1
  · intro f hf
    obtain ⟨c,hc⟩ := hcode f hf
    have hcg : Good c := ⟨f,hf,hc⟩
    have hcm : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcg⟩
    have hp := hrep c hcm
    refine ⟨rep c,Finset.mem_image.mpr ⟨c,hcm,rfl⟩,?_⟩
    intro z hz
    have hsample : ∀ w ∈ S, ‖rep c w-f w‖ ≤ ε/2 := by
      intro w hw
      let v : ↥S := ⟨w,hw⟩
      have h₁ := hp.2 v
      have h₂ := hc v
      change ‖rep c w-(c v).val‖ ≤ ε/4 at h₁
      change ‖f w-(c v).val‖ ≤ ε/4 at h₂
      have h := norm_sub_le (rep c v.val-(c v).val) (f v.val-(c v).val)
      have heq : (rep c v.val-(c v).val)-(f v.val-(c v).val) = rep c w-f w := by
        dsimp [v]
        ring
      rw [heq] at h
      linarith
    have hb := sampled_normalized_error hf hp.1 hs hs1 S hS hnet hsample hz
    change ‖rep c z-f z‖ ≤ ε/2+2*M*η at hb
    have hηeq : 8*(M+1)*η = ε := by
      dsimp [η]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (show 8*(M+1) ≠ 0 by positivity)]
    have hηM : 0 ≤ M*η := mul_nonneg hM hη.le
    have hmarg : 2*M*η ≤ ε/2 := by nlinarith only [hηeq,hη.le,hηM]
    linarith

#print axioms finite_disk_net
#print axioms normalized_value_bound
#print axioms normalized_finite_prototypes
end BlochFresh
