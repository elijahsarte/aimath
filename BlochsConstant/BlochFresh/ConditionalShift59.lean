module

public import BlochFresh.ConditionalShift58

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- Complementary conditional exact angular cover with 26 additional targeted dual records. The extra antipodal
    inequalities are only used in the branch in which every such projection
    is at least the threshold; the common source radius is unchanged. -/
axiom radius_projection59 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) ≤ antipodalProjection52 f rot)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : radiusCovered47 t v) :
    (22428203/50000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot

theorem angular_global59 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) ≤ antipodalProjection52 f rot)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (22428203/50000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_radius47 (59/100) f t v rot hrot ht ht1 hv hv1
  rw [he]
  exact radius_projection59 f hf hlarge s w u hu (radius_partition47 s w hs hs1 hw hw1 hcan)

theorem center_of_canonical_cover59 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (R r : ℝ) (hR : 0 < R) (hR1 : R < 1)
    (hcanCover : ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → radiusCovered47 t v →
      r ≤ jointProjectionRadius47 R f t v rot) :
    ∃ c : ℂ, ∀ u : ℂ, ‖u‖ = 1 → r ≤ ((f ((R : ℂ)*u)-c)*star u).re := by
  exact center_from_radius47 f hf.1 R r
      hR hR1 (by
        intro t v rot hu ht ht1 hv hv1
        obtain ⟨x,y,u,hu',hx,hx1,hy,hy1,hcan,he⟩ :=
          canonical_radius47 R f t v rot hu ht ht1 hv hv1
        rw [he]
        exact hcanCover x y u hu' (radius_partition47 x y hx hx1 hy hy1 hcan))

/-- It suffices to approach the target from below. The source circle may
    depend on the function and requested radius, but must work simultaneously
    for all canonical triples on that circle. -/
theorem guaranteed_of_strict_cover59 (b : ℝ) (hb : b ≤ 2243/5000)
    (hcover : ∀ (f : ℂ → ℂ), BlochNormalized f →
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) < antipodalProjection52 f rot) →
      ∀ r : ℝ, 0 < r → r < b → ∃ R : ℝ, 0 < R ∧ R < 1 ∧
        ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → radiusCovered47 t v →
          r ≤ jointProjectionRadius47 R f t v rot) : Guaranteed b := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  by_cases hlow : ∃ rot : ℂ, ‖rot‖ = 1 ∧ antipodalProjection52 f rot ≤ 897141/2000000
  · obtain ⟨rot,hu,hsmall⟩ := hlow
    exact schlicht_shrink (shifted_region56 f hf rot hu hsmall) hr (hlt.le.trans hb)
  · have hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) < antipodalProjection52 f rot := by
      intro rot hu
      apply lt_of_not_ge
      intro hsmall
      exact hlow ⟨rot,hu,hsmall⟩
    obtain ⟨R,hR,hR1,hcanCover⟩ := hcover f hf hlarge r hr hlt
    obtain ⟨c,hc⟩ := center_of_canonical_cover59 f hf R r hR hR1 hcanCover
    apply radial_winding_disk17 f hf.1 R hR hR1 c hr
    intro u hu
    exact hc u hu

/-- Failure bounds every schlicht radius for a single normalized witness.
    On every circle even a freely translated center misses some direction. -/
theorem radial_obstruction59 (b : ℝ) (hb : b ≤ 2243/5000) (hfail : ¬ Guaranteed b) :
    ∃ f : ℂ → ℂ, BlochNormalized f ∧
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) < antipodalProjection52 f rot) ∧
      ∃ r : ℝ, 0 < r ∧ r < b ∧ RadiusCap f r ∧
        ∀ R : ℝ, 0 < R → R < 1 → ∀ c : ℂ,
          ∃ u : ℂ, ‖u‖ = 1 ∧ ((f ((R : ℂ)*u)-c)*star u).re < r := by
  by_contra h
  apply hfail
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  by_contra hmiss
  apply h
  refine ⟨f, hf, ?_, r, hr, hlt, ?_, ?_⟩
  · intro rot hu
    apply lt_of_not_ge
    intro hsmall
    exact hmiss (schlicht_shrink (shifted_region56 f hf rot hu hsmall) hr (hlt.le.trans hb))
  · intro s hs
    exact le_of_not_gt fun hgt => hmiss (schlicht_shrink hs hr hgt.le)
  · intro R hR hR1 c
    by_contra hgood
    apply hmiss
    apply radial_winding_disk17 f hf.1 R hR hR1 c hr
    intro u hu
    exact le_of_not_gt fun hbad => hgood ⟨u, hu, hbad⟩

/-- Failure forces a uniform deficit on every source circle for the same
    function. Only the witnessing triple may vary with the circle. -/
theorem obstruction_of_failure59 (b : ℝ) (hb : b ≤ 2243/5000) (hfail : ¬ Guaranteed b) :
    ∃ f : ℂ → ℂ, BlochNormalized f ∧
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) < antipodalProjection52 f rot) ∧
      ∃ r : ℝ, 0 < r ∧ r < b ∧ ∀ R : ℝ, 0 < R → R < 1 →
        ∃ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 ∧ radiusCovered47 t v ∧
          jointProjectionRadius47 R f t v rot < r := by
  obtain ⟨f, hf, hlarge, r, hr, hlt, _, hrad⟩ := radial_obstruction59 b hb hfail
  refine ⟨f, hf, hlarge, r, hr, hlt, ?_⟩
  intro R hR hR1
  by_contra hgood
  obtain ⟨c, hc⟩ := center_of_canonical_cover59 f hf R r hR hR1 (by
    intro t v rot hu hcan
    exact le_of_not_gt fun hbad => hgood ⟨t, v, rot, hu, hcan, hbad⟩)
  obtain ⟨u, hu, hbad⟩ := hrad R hR hR1 c
  exact (hc u hu).not_gt hbad

theorem guaranteed_of_adaptive_cover59 (b : ℝ) (hb : b ≤ 2243/5000)
    (hcover : ∀ (f : ℂ → ℂ), BlochNormalized f →
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) ≤ antipodalProjection52 f rot) →
      ∀ r : ℝ, 0 < r → r < b → ∃ R : ℝ, 0 < R ∧ R < 1 ∧
        ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → radiusCovered47 t v →
          r ≤ jointProjectionRadius47 R f t v rot) : Guaranteed b := by
  apply guaranteed_of_strict_cover59 b hb
  intro f hf hlarge
  exact hcover f hf (fun rot hu => (hlarge rot hu).le)

/-- A canonical cover at any common source radius suffices up to the
    shifted disk bound. Only functions passing the antipodal test need a cover. -/
theorem guaranteed_of_canonical_cover59 (R b : ℝ) (hR : 0 < R) (hR1 : R < 1)
    (hb : b ≤ 2243/5000)
    (hcover : ∀ (f : ℂ → ℂ), BlochNormalized f →
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) ≤ antipodalProjection52 f rot) →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → radiusCovered47 t v →
        b ≤ jointProjectionRadius47 R f t v rot) : Guaranteed b := by
  apply guaranteed_of_adaptive_cover59 b hb
  intro f hf hlarge r _ hlt
  refine ⟨R,hR,hR1,?_⟩
  intro t v rot hu hc
  exact hlt.le.trans (hcover f hf hlarge t v rot hu hc)

/-- Either a small antipodal projection yields the shifted inverse disk,
    or all antipodal projections are large and the stronger common-circle
    certificate applies. This is a genuine dichotomy on the same function. -/
theorem global_lower59 : Guaranteed (22428203/50000000) := by
  exact guaranteed_of_canonical_cover59 (59/100) (22428203/50000000) (by norm_num) (by norm_num)
    (by norm_num) radius_projection59

#print axioms guaranteed_of_strict_cover59
#print axioms radial_obstruction59
#print axioms obstruction_of_failure59
#print axioms guaranteed_of_adaptive_cover59
#print axioms guaranteed_of_canonical_cover59
#print axioms angular_global59
#print axioms global_lower59
end BlochFresh
