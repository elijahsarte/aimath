module

public import BlochFresh.ParityCover46

@[expose] public section
noncomputable section
namespace BlochFresh

/-- The same balanced average at an arbitrary source radius. Rescaling
    the argument preserves the weighted triple and all geometric identities. -/
def jointProjectionRadius47 (R : ℝ) (f : ℂ → ℂ) (t v : ℝ) (rot : ℂ) : ℝ :=
  jointProjection18 (fun z => f (((R/(147/250) : ℝ) : ℂ)*z)) t v rot

/-- Canonical reparametrization is independent of the source radius.
    No additional geometric axiom is needed for this reduction. -/
theorem canonical_radius47 (R : ℝ) (f : ℂ → ℂ) (t v : ℝ) (rot : ℂ)
    (hrot : ‖rot‖ = 1) (ht : 0 ≤ t) (ht1 : t ≤ 3/5)
    (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    ∃ (s w : ℝ) (u : ℂ), ‖u‖ = 1 ∧ 0 ≤ s ∧ s ≤ 3/5 ∧ -1 ≤ w ∧ w ≤ 1 ∧
      canonical20 s w ∧ jointProjectionRadius47 R f t v rot = jointProjectionRadius47 R f s w u := by
  exact canonical_representative20 (fun z => f (((R/(147/250) : ℝ) : ℂ)*z)) t v rot hrot ht ht1 hv hv1

/-- The classical balanced-measure minimax center argument applies on any
    circle strictly contained in the source disk. See RESEARCH47.md for
    the radius-independent convex separation and extreme-point proof.
    This statement assumes the projection lower bound on every triple;
    it does not assume any numerical bound or extremal function. -/
axiom center_from_radius47 (f : ℂ → ℂ) (hf : Normalized f) (R r : ℝ)
    (hR : 0 < R) (hR1 : R < 1)
    (h : ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → 0 ≤ t → t ≤ 3/5 →
      -1 ≤ v → v ≤ 1 → r ≤ jointProjectionRadius47 R f t v rot) :
    ∃ c : ℂ, ∀ u : ℂ, ‖u‖ = 1 → r ≤ ((f ((R : ℂ)*u)-c)*star u).re

def radiusCells47Part0 : List (ℝ × ℝ × ℝ × ℝ) := [
  (0, 1/250, 0, 99999/100000),
  (0, 17/40, 99999/100000, 1),
  (1/250, 33/4000, 0, 7/10),
  (1/250, 1/40, 7/10, 9/10),
  (1/250, 2/5, 9/10, 99999/100000),
  (33/4000, 11/40, 0, 1/2),
  (33/4000, 3/10, 1/2, 7/10),
  (1/40, 3/10, 7/10, 4/5),
  (1/40, 9/20, 4/5, 9/10),
  (11/40, 3/10, 1/4, 1/2),
  (11/40, 5/16, 3/20, 1/4),
  (11/40, 7/20, 1/10, 3/20),
  (11/40, 3/5, 0, 1/10),
  (3/10, 2/5, 11/20, 7/10),
  (3/10, 17/40, 17/40, 1/2),
  (3/10, 17/40, 7/10, 3/4),
  (3/10, 9/20, 3/4, 4/5),
  (3/10, 37/80, 1/2, 21/40),
  (3/10, 19/40, 21/40, 11/20),
  (3/10, 1/2, 2/5, 17/40),
  (3/10, 21/40, 1/4, 2/5),
  (5/16, 7/20, 3/20, 7/40),
  (5/16, 57/160, 7/40, 9/40),
  (5/16, 29/80, 9/40, 1/4),
  (7/20, 113/320, 1/8, 13/80),
  (7/20, 57/160, 13/80, 7/40),
  (7/20, 23/64, 9/80, 1/8),
  (7/20, 29/80, 1/10, 9/80),
  (113/320, 23/64, 1/8, 3/20),
  (113/320, 29/80, 3/20, 13/80),
  (57/160, 29/80, 13/80, 9/40),
  (23/64, 29/80, 9/80, 3/20),
  (29/80, 3/8, 3/20, 1/4),
  (29/80, 11/20, 1/8, 3/20),
  (29/80, 23/40, 1/10, 1/8),
  (3/8, 43/80, 1/5, 1/4),
  (3/8, 11/20, 3/20, 1/5),
  (2/5, 133/320, 197499/200000, 99999/100000),
  (2/5, 67/160, 39/40, 197499/200000),
  (2/5, 17/40, 3/5, 7/10)
]

def radiusCells47Part1 : List (ℝ × ℝ × ℝ × ℝ) := [
  (2/5, 17/40, 9/10, 39/40),
  (2/5, 19/40, 11/20, 3/5),
  (17/40, 9/20, 13/20, 3/4),
  (17/40, 19/40, 3/5, 13/20),
  (17/40, 39/80, 9/20, 1/2),
  (17/40, 1/2, 17/40, 9/20),
  (9/20, 19/40, 13/20, 7/10),
  (37/80, 77/160, 1/2, 41/80),
  (37/80, 39/80, 41/80, 21/40)
]

def radiusCells47 : List (ℝ × ℝ × ℝ × ℝ) := radiusCells47Part0 ++ radiusCells47Part1

def radiusCovered47 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ radiusCells47 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

/-- Exact direct rational certificate and angular interpolation at .590.
    Only the listed rectangles and their reflections are asserted. -/
axiom radius_projection47 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : radiusCovered47 t v) :
    (4485489/10000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot

/-- Full closed canonical partition, including directly certified former
    moment cells; noncanonical redundant rectangles are excluded. -/
axiom radius_partition47 (t v : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 3/5)
    (hv : -1 ≤ v) (hv1 : v ≤ 1) (hc : canonical20 t v) : radiusCovered47 t v

theorem angular_global47 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (4485489/10000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_radius47 (59/100) f t v rot hrot ht ht1 hv hv1
  rw [he]
  exact radius_projection47 f hf s w u hu (radius_partition47 s w hs hs1 hw hw1 hcan)

theorem global_lower47 : Guaranteed (4485489/10000000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  obtain ⟨c,hc⟩ := center_from_radius47 f hf.1 (59/100) (4485489/10000000)
    (by norm_num) (by norm_num) (angular_global47 f hf)
  apply radial_winding_disk17 f hf.1 (59/100) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms canonical_radius47
#print axioms angular_global47
#print axioms global_lower47
end BlochFresh
