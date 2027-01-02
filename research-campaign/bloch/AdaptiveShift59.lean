module

public import BlochFresh.ConditionalShift59

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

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

/-- A cover only needs to beat the proposed cap. The improvement and
    the source circle may both depend on that cap. -/
theorem guaranteed_of_cap_improvement59 (b : ℝ) (hb : b ≤ 2243/5000)
    (himprove : ∀ (f : ℂ → ℂ), BlochNormalized f →
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) < antipodalProjection52 f rot) →
      ∀ r : ℝ, 0 < r → r < b → RadiusCap f r →
        ∃ R s : ℝ, 0 < R ∧ R < 1 ∧ r < s ∧
          ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → radiusCovered47 t v →
            s ≤ jointProjectionRadius47 R f t v rot) : Guaranteed b := by
  by_contra hfail
  obtain ⟨f, hf, hlarge, r, hr, hlt, hcap, _⟩ := radial_obstruction59 b hb hfail
  obtain ⟨R, s, hR, hR1, hrs, hcover⟩ := himprove f hf hlarge r hr hlt hcap
  obtain ⟨c, hc⟩ := center_of_canonical_cover59 f hf R s hR hR1 hcover
  exact hrs.not_ge (hcap s (radial_winding_disk17 f hf.1 R hR hR1 c (hr.trans hrs) hc))

/-- Cofinal tests tolerate losses tending to zero at any rate. -/
theorem guaranteed_of_vanishing_loss59 (b : ℝ) (hb : b ≤ 2243/5000)
    (tests : Set ℝ) (loss : ℝ → ℝ)
    (hcofinal : ∀ r : ℝ, 0 < r → r < b → ∃ q ∈ tests, r < q ∧ q < b)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, a < b ∧
      ∀ q ∈ tests, a < q → q < b → loss q ≤ ε)
    (hcover : ∀ (f : ℂ → ℂ), BlochNormalized f →
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) < antipodalProjection52 f rot) →
      ∀ q ∈ tests, 0 < q → q < b → RadiusCap f q →
        ∃ R : ℝ, 0 < R ∧ R < 1 ∧
          ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → radiusCovered47 t v →
            q - loss q ≤ jointProjectionRadius47 R f t v rot) : Guaranteed b := by
  apply guaranteed_of_cap_improvement59 b hb
  intro f hf hlarge r hr hlt hcap
  obtain ⟨a, ha, htail⟩ := hsmall ((b - r) / 2) (by linarith)
  obtain ⟨q, hq, hnear, hqb⟩ := hcofinal (max a ((r + b) / 2))
    (lt_of_lt_of_le (by linarith) (le_max_right _ _)) (max_lt ha (by linarith))
  obtain ⟨haq, hmid⟩ := max_lt_iff.mp hnear
  have hrq : r < q := by linarith
  have himprove : r < q - loss q := by linarith [htail q hq haq hqb]
  have hcapq : RadiusCap f q := fun s hs => (hcap s hs).trans hrq.le
  obtain ⟨R, hR, hR1, hc⟩ := hcover f hf hlarge q hq (hr.trans hrq) hqb hcapq
  exact ⟨R, q - loss q, hR, hR1, himprove, hc⟩

#print axioms guaranteed_of_vanishing_loss59

/-- Exact covers are the zero-loss case. -/
theorem guaranteed_of_cofinal_caps59 (b : ℝ) (hb : b ≤ 2243/5000)
    (tests : Set ℝ)
    (hcofinal : ∀ r : ℝ, 0 < r → r < b → ∃ q ∈ tests, r < q ∧ q < b)
    (hcover : ∀ (f : ℂ → ℂ), BlochNormalized f →
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) < antipodalProjection52 f rot) →
      ∀ q ∈ tests, 0 < q → q < b → RadiusCap f q →
        ∃ R : ℝ, 0 < R ∧ R < 1 ∧
          ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → radiusCovered47 t v →
            q ≤ jointProjectionRadius47 R f t v rot) : Guaranteed b := by
  apply guaranteed_of_vanishing_loss59 b hb tests (fun _ => 0) hcofinal
  · intro ε hε
    exact ⟨b - 1, by linarith, fun _ _ _ _ => hε.le⟩
  · simpa only [sub_zero] using hcover

/-- Rational test radii can also be restricted to any final interval. -/
theorem rational_caps_cofinal59 (a b : ℝ) (hab : a < b) :
    ∀ r : ℝ, 0 < r → r < b →
      ∃ q ∈ {x : ℝ | a < x ∧ ∃ y : ℚ, (y : ℝ) = x}, r < q ∧ q < b := by
  intro r _ hr
  obtain ⟨y, hy, hyb⟩ := exists_rat_btwn (max_lt hab hr)
  exact ⟨(y : ℝ), ⟨(le_max_left a r).trans_lt hy, y, rfl⟩,
    (le_max_right a r).trans_lt hy, hyb⟩

/-- A fixed nonnegative multiple of the remaining gap is an admissible
    loss. Choose the cap within (b - r)/(1 + C) of b. -/
theorem guaranteed_of_linear_loss59 (C : ℝ) (hC : 0 ≤ C) (a b : ℝ) (hab : a < b) (hb : b ≤ 2243/5000)
    (hcover : ∀ (f : ℂ → ℂ), BlochNormalized f →
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) < antipodalProjection52 f rot) →
      ∀ q : ℚ, a < (q : ℝ) → 0 < (q : ℝ) → (q : ℝ) < b → RadiusCap f (q : ℝ) →
        ∃ R : ℝ, 0 < R ∧ R < 1 ∧
          ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → radiusCovered47 t v →
            (q : ℝ) - C * (b - (q : ℝ)) ≤ jointProjectionRadius47 R f t v rot) : Guaranteed b := by
  apply guaranteed_of_cap_improvement59 b hb
  intro f hf hlarge r hr hlt hcap
  have hd : 0 < 1 + C := by linarith
  have hgap : 0 < (b - r) / (1 + C) := div_pos (sub_pos.mpr hlt) hd
  obtain ⟨x, ⟨ha, q, rfl⟩, hnear, hqb⟩ :=
    rational_caps_cofinal59 a b hab (max r (b - (b - r) / (1 + C)))
      (hr.trans_le (le_max_left _ _)) (max_lt hlt (by linarith))
  have hrq := (le_max_left _ _).trans_lt hnear
  have hclose := (le_max_right _ _).trans_lt hnear
  have hmul := (lt_div_iff₀ hd).mp
    (show b - (q : ℝ) < (b - r) / (1 + C) by linarith)
  have hcapq : RadiusCap f (q : ℝ) := fun s hs => (hcap s hs).trans hrq.le
  obtain ⟨R, hR, hR1, hc⟩ := hcover f hf hlarge q ha (hr.trans hrq) hqb hcapq
  exact ⟨R, (q : ℝ) - C * (b - (q : ℝ)), hR, hR1, by linarith only [hmul], hc⟩

#print axioms guaranteed_of_linear_loss59

/-- Allow a loss of b - q at every rational test cap q. Choosing q above
    the midpoint of the failed cap and b still gives a strict improvement. -/
theorem guaranteed_of_approximate_caps59 (a b : ℝ) (hab : a < b) (hb : b ≤ 2243/5000)
    (hcover : ∀ (f : ℂ → ℂ), BlochNormalized f →
      (∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) < antipodalProjection52 f rot) →
      ∀ q : ℚ, a < (q : ℝ) → 0 < (q : ℝ) → (q : ℝ) < b → RadiusCap f (q : ℝ) →
        ∃ R : ℝ, 0 < R ∧ R < 1 ∧
          ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → radiusCovered47 t v →
            2 * (q : ℝ) - b ≤ jointProjectionRadius47 R f t v rot) : Guaranteed b := by
  apply guaranteed_of_cap_improvement59 b hb
  intro f hf hlarge r hr hlt hcap
  obtain ⟨x, ⟨ha, q, rfl⟩, hmid, hqb⟩ :=
    rational_caps_cofinal59 a b hab ((r + b) / 2) (by linarith) (by linarith)
  have hrq : r < (q : ℝ) := by linarith
  have hcapq : RadiusCap f (q : ℝ) := fun s hs => (hcap s hs).trans hrq.le
  obtain ⟨R, hR, hR1, hc⟩ := hcover f hf hlarge q ha (hr.trans hrq) hqb hcapq
  exact ⟨R, 2 * (q : ℝ) - b, hR, hR1, by linarith, hc⟩

#print axioms guaranteed_of_approximate_caps59
#print axioms rational_caps_cofinal59
#print axioms guaranteed_of_cofinal_caps59
#print axioms guaranteed_of_cap_improvement59
#print axioms guaranteed_of_strict_cover59
#print axioms radial_obstruction59
#print axioms obstruction_of_failure59
#print axioms guaranteed_of_adaptive_cover59
#print axioms guaranteed_of_canonical_cover59
end BlochFresh
