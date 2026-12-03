module

public import BlochFresh.WeightedUpper

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- A right inverse is regular at every point of its target disk. -/
theorem inverse_regular_at {f g : ℂ → ℂ} {c w : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f unitDisk) (hg : DifferentiableOn ℂ g (Metric.ball c r))
    (hm : MapsTo g (Metric.ball c r) unitDisk)
    (hi : ∀ y ∈ Metric.ball c r, f (g y) = y) (hw : w ∈ Metric.ball c r) :
    deriv f (g w) ≠ 0 := by
  have hz := hm hw
  have hfd := ((hf (g w) hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hgd := ((hg w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have hcomp := hfd.comp w hgd
  have heq : (fun y => f (g y)) =ᶠ[𝓝 w] (fun y => y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
    exact hi y hy
  have hd := heq.deriv_eq
  have hid : deriv (fun y : ℂ => y) w = 1 := (hasDerivAt_id w).deriv
  change deriv (f ∘ g) w = deriv (fun y : ℂ => y) w at hd
  rw [hcomp.deriv, hid] at hd
  intro hzero
  rw [hzero, zero_mul] at hd
  exact zero_ne_one hd

/-- Uniqueness of a lift on a preconnected parameter space. Only the selected
    inverse branch needs to be regular. This permits a lift ending at the
    boundary or at a critical point on a particular sheet. -/
theorem inverse_lift_unique {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : ℂ → ℂ} {A B : X → ℂ}
    (hA : Continuous A) (hB : Continuous B)
    (hreg : ∀ x, B x ∈ unitDisk ∧ deriv f (B x) ≠ 0)
    (hf : DifferentiableOn ℂ f unitDisk) (he : ∀ x, f (A x) = f (B x))
    (hseed : ∃ x, A x = B x) : ∀ x, A x = B x := by
  let E : Set X := {x | A x = B x}
  have hclosed : IsClosed E := isClosed_eq hA hB
  have hopen : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx' : A x = B x := hx
    have hz := (hreg x).1
    have hd := (hf.analyticAt (Metric.isOpen_ball.mem_nhds hz)).hasStrictDerivAt
    have hl := hd.eventually_left_inverse (hreg x).2
    have hA' : Tendsto A (𝓝 x) (𝓝 (B x)) := by
      rw [← hx']
      exact hA.continuousAt
    have hB' : Tendsto B (𝓝 x) (𝓝 (B x)) := hB.continuousAt
    have ha := hA'.eventually hl
    have hb := hB'.eventually hl
    filter_upwards [ha,hb] with y hyA hyB
    change A y = B y
    rw [he y] at hyA
    exact hyA.symm.trans hyB
  have hne : E.Nonempty := hseed
  have hclopen : IsClopen E := by
    exact ⟨hclosed,hopen⟩
  have hall : E = univ := hclopen.eq_univ hne
  intro x
  have hx : x ∈ E := by rw [hall]; exact mem_univ x
  exact hx

/-- If an inverse disk reaches a convex face containing its center lift, its
    branch agrees with that face chart throughout their intersection. A
    critical vertex on that sheet suffices; other sheets may be regular. -/
theorem face_local_obstruction {f g h : ℂ → ℂ} {T : Set ℂ} {c v : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f unitDisk) (hg : DifferentiableOn ℂ g (Metric.ball c r))
    (hm : MapsTo g (Metric.ball c r) unitDisk) (hi : ∀ y ∈ Metric.ball c r, f (g y) = y)
    (hr : 0 < r) (hT : Convex ℝ T) (hc : c ∈ T) (hv : v ∈ T)
    (hvr : v ∈ Metric.ball c r) (hh : ContinuousOn h T)
    (hhInv : ∀ y ∈ T, f (h y) = y) (hseed : h c = g c)
    (hcrit : deriv f (h v) = 0) : False := by
  let S := T ∩ Metric.ball c r
  have hS : IsPreconnected S := (hT.inter (convex_ball c r)).isPreconnected
  let _ : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.mp hS
  let A : ↥S → ℂ := fun x => h x
  let B : ↥S → ℂ := fun x => g x
  have hA : Continuous A := continuousOn_iff_continuous_domRestrict.mp (hh.mono inter_subset_left)
  have hB : Continuous B := continuousOn_iff_continuous_domRestrict.mp (hg.continuousOn.mono inter_subset_right)
  have hreg : ∀ x : ↥S, B x ∈ unitDisk ∧ deriv f (B x) ≠ 0 :=
    fun x => ⟨hm x.property.2, inverse_regular_at hf hg hm hi x.property.2⟩
  have he : ∀ x : ↥S, f (A x) = f (B x) := fun x =>
    (hhInv x x.property.1).trans (hi x x.property.2).symm
  have hstart : ∃ x : ↥S, A x = B x := ⟨⟨c,hc,Metric.mem_ball_self hr⟩,hseed⟩
  have hsame := inverse_lift_unique (f := f) hA hB hreg hf he hstart
  have hend : h v = g v := hsame ⟨v,hv,hvr⟩
  rw [hend] at hcrit
  exact inverse_regular_at hf hg hm hi hvr hcrit

/-- Face-local upper bound. For each source point one needs one convex chart
    and a nearby critical vertex, not a target value ramified on every sheet. -/
theorem radius_cap_from_faces {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f unitDisk)
    (faces : ∀ z ∈ unitDisk, ∃ (T : Set ℂ) (h : ℂ → ℂ) (v : ℂ),
      Convex ℝ T ∧ f z ∈ T ∧ v ∈ T ∧ dist v (f z) ≤ R ∧ ContinuousOn h T ∧
      (∀ y ∈ T, f (h y) = y) ∧ h (f z) = z ∧ deriv f (h v) = 0) : RadiusCap f R := by
  intro r hr
  by_contra! hbad
  obtain ⟨hr,c,g,hg,hm,hi⟩ := hr
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  obtain ⟨T,h,v,hT,hcT,hv,hclose,hcont,hinv,hseed,hcrit⟩ := faces (g c) (hm hc)
  rw [hi c hc] at hcT hclose hseed
  exact face_local_obstruction hf hg hm hi hr hT hcT hv
    (Metric.mem_ball.mpr (lt_of_le_of_lt hclose hbad)) hcont hinv hseed hcrit

/-- Direct geometric cap for triangular charts on individual sheets. -/
theorem radius_cap_from_triangular_faces {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f unitDisk) (hR : 0 ≤ R)
    (faces : ∀ z ∈ unitDisk, ∃ (T : Set ℂ) (h : ℂ → ℂ) (a b c o : ℂ) (u v : ℝ),
      Convex ℝ T ∧ f z ∈ T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧
      0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ f z = a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a) ∧
      dist o a ≤ R ∧ dist o b ≤ R ∧ dist o c ≤ R ∧ ContinuousOn h T ∧
      (∀ y ∈ T, f (h y) = y) ∧ h (f z) = z ∧
      deriv f (h a) = 0 ∧ deriv f (h b) = 0 ∧ deriv f (h c) = 0) : RadiusCap f R := by
  apply radius_cap_from_faces hf
  intro z hz
  obtain ⟨T,h,a,b,c,o,u,v,hT,hzT,ha,hb,hc,hu,hv,huv,hpos,hoa,hob,hoc,hcont,hinv,hseed,hca,hcb,hcc⟩ := faces z hz
  have hn := triangle_near_vertex a b c o u v R hu hv huv hR hoa hob hoc
  change dist (a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a)) a ≤ R ∨
    dist (a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a)) b ≤ R ∨
    dist (a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a)) c ≤ R at hn
  rw [← hpos] at hn
  rcases hn with hn | hn | hn
  · exact ⟨T,h,a,hT,hzT,ha,by rw [dist_comm]; exact hn,hcont,hinv,hseed,hca⟩
  · exact ⟨T,h,b,hT,hzT,hb,by rw [dist_comm]; exact hn,hcont,hinv,hseed,hcb⟩
  · exact ⟨T,h,c,hT,hzT,hc,by rw [dist_comm]; exact hn,hcont,hinv,hseed,hcc⟩

/-- A source path to a critical point or to the source boundary gives a cap
    without global ramification or a face decomposition. -/
theorem radius_cap_from_escape_paths {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f unitDisk)
    (paths : ∀ z ∈ unitDisk, ∃ A : ↥(Icc (0 : ℝ) 1) → ℂ,
      Continuous A ∧ Continuous (fun x => f (A x)) ∧
      A ⟨0,by norm_num⟩ = z ∧ (∀ x, dist (f (A x)) (f z) ≤ R) ∧
      (A ⟨1,by norm_num⟩ ∉ unitDisk ∨ deriv f (A ⟨1,by norm_num⟩) = 0)) : RadiusCap f R := by
  intro r hr
  by_contra! hbad
  obtain ⟨hr,c,g,hg,hm,hi⟩ := hr
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  obtain ⟨A,hA,hfA,hstart,hdist,hend⟩ := paths (g c) (hm hc)
  let S := Icc (0 : ℝ) 1
  let _ : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hmap : MapsTo (fun x : ↥S => f (A x)) univ (Metric.ball c r) := by
    intro x _
    have h := hdist x
    rw [hi c hc] at h
    exact Metric.mem_ball.mpr (lt_of_le_of_lt h hbad)
  let B : ↥S → ℂ := fun x => g (f (A x))
  have hB : Continuous B := continuousOn_univ.mp (hg.continuousOn.comp hfA.continuousOn hmap)
  have hreg : ∀ x : ↥S, B x ∈ unitDisk ∧ deriv f (B x) ≠ 0 := fun x =>
    ⟨hm (hmap (mem_univ x)), inverse_regular_at hf hg hm hi (hmap (mem_univ x))⟩
  have he : ∀ x : ↥S, f (A x) = f (B x) := fun x => (hi _ (hmap (mem_univ x))).symm
  have hseed : ∃ x : ↥S, A x = B x := by
    refine ⟨⟨0,by norm_num [S]⟩,?_⟩
    change A ⟨0,by norm_num [S]⟩ = g (f (A ⟨0,by norm_num [S]⟩))
    rw [hstart,hi c hc]
  have heq := inverse_lift_unique (f := f) hA hB hreg hf he hseed
  let x : ↥S := ⟨1,by norm_num [S]⟩
  have h := hreg x
  rw [← heq x] at h
  rcases hend with hn | hz
  · exact hn h.1
  · exact h.2 hz

#print axioms inverse_regular_at
#print axioms inverse_lift_unique
#print axioms face_local_obstruction
#print axioms radius_cap_from_faces
#print axioms radius_cap_from_triangular_faces
#print axioms radius_cap_from_escape_paths
end BlochFresh
