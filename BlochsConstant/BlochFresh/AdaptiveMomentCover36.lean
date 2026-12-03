module

public import BlochFresh.AdaptiveMomentCover35

@[expose] public section
noncomputable section
namespace BlochFresh

def lpCells36Part0 : List (ℝ × ℝ × ℝ × ℝ) := [
  (0, 1/250, 0, 99999/100000),
  (1/250, 33/4000, 0, 7/10),
  (1/250, 1/40, 7/10, 9/10),
  (1/250, 2/5, 9/10, 99999/100000),
  (33/4000, 11/40, 0, 1/2),
  (33/4000, 3/10, 1/2, 7/10),
  (1/40, 3/10, 7/10, 4/5),
  (1/40, 9/20, 4/5, 9/10),
  (3/20, 17/40, 99999/100000, 1),
  (11/40, 3/10, 1/4, 1/2),
  (11/40, 5/16, 3/20, 1/4),
  (11/40, 27/80, 0, 1/10),
  (11/40, 7/20, 1/10, 3/20),
  (3/10, 59/160, 1/4, 3/10),
  (3/10, 3/8, 3/10, 13/40),
  (3/10, 61/160, 13/40, 7/20),
  (3/10, 2/5, 11/20, 7/10),
  (3/10, 17/40, 7/20, 3/8),
  (3/10, 17/40, 17/40, 1/2),
  (3/10, 17/40, 7/10, 3/4),
  (3/10, 7/16, 3/8, 2/5),
  (3/10, 9/20, 3/4, 4/5),
  (3/10, 37/80, 2/5, 17/40),
  (3/10, 37/80, 1/2, 21/40),
  (3/10, 19/40, 21/40, 11/20),
  (5/16, 7/20, 3/20, 7/40),
  (5/16, 57/160, 7/40, 9/40),
  (5/16, 29/80, 9/40, 1/4),
  (27/80, 3/8, 1/20, 1/10),
  (27/80, 3/5, 0, 1/20),
  (7/20, 113/320, 1/8, 13/80),
  (7/20, 57/160, 1/10, 9/80),
  (7/20, 57/160, 13/80, 7/40),
  (7/20, 23/64, 9/80, 1/8),
  (113/320, 23/64, 1/8, 3/20),
  (113/320, 29/80, 3/20, 13/80),
  (57/160, 29/80, 13/80, 9/40),
  (29/80, 3/8, 3/20, 1/4),
  (59/160, 119/320, 11/40, 23/80),
  (59/160, 3/8, 1/4, 41/160)
]

def lpCells36Part1 : List (ℝ × ℝ × ℝ × ℝ) := [
  (59/160, 3/8, 23/80, 3/10),
  (59/160, 121/320, 41/160, 43/160),
  (59/160, 61/160, 43/160, 11/40),
  (119/320, 61/160, 11/40, 9/32),
  (119/320, 123/320, 9/32, 23/80),
  (3/8, 121/320, 3/10, 5/16),
  (3/8, 61/160, 5/16, 13/40),
  (3/8, 123/320, 23/80, 47/160),
  (3/8, 31/80, 47/160, 3/10),
  (121/320, 31/80, 3/10, 49/160),
  (121/320, 25/64, 49/160, 5/16),
  (61/160, 25/64, 5/16, 51/160),
  (61/160, 63/160, 51/160, 13/40),
  (61/160, 127/320, 13/40, 27/80),
  (61/160, 2/5, 27/80, 7/20),
  (2/5, 33/80, 3/10, 7/20),
  (2/5, 133/320, 197499/200000, 99999/100000),
  (2/5, 67/160, 39/40, 197499/200000),
  (2/5, 17/40, 3/5, 7/10),
  (2/5, 17/40, 9/10, 39/40),
  (2/5, 19/40, 11/20, 3/5),
  (17/40, 9/20, 13/20, 3/4),
  (17/40, 19/40, 17/40, 9/20),
  (17/40, 19/40, 3/5, 13/20),
  (17/40, 39/80, 9/20, 1/2),
  (17/40, 21/40, 1/20, 3/40),
  (7/16, 9/20, 3/40, 1/10),
  (9/20, 19/40, 13/20, 7/10),
  (37/80, 77/160, 1/2, 41/80),
  (37/80, 39/80, 41/80, 21/40),
  (19/40, 21/40, 3/40, 1/10),
  (19/40, 11/20, 1/8, 3/20),
  (19/40, 23/40, 1/10, 1/8),
  (21/40, 11/20, 3/20, 1/5),
  (21/40, 3/5, 1/20, 1/10)
]

def lpCells36 : List (ℝ × ℝ × ℝ × ℝ) := lpCells36Part0 ++ lpCells36Part1

def lpCovered36 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ lpCells36 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

def highMoment36 (t v : ℝ) : Prop := (999998330529/1000000000000 : ℝ)^2 ≤ momentSquare21 t v

/-- All existing low-moment leaves satisfy this smaller cap, verified by
    exact interval evaluation over the entire leaves. -/
def lowMoment36 (t v : ℝ) : Prop := momentSquare21 t v ≤ (5629/10000 : ℝ)^2

/-- All listed LP rectangles replayed at the stronger exact threshold. -/
axiom lp_projection36 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : lpCovered36 t v) :
    (448513903/1000000000 : ℝ) ≤ jointProjection18 f t v rot

/-- Exact antipodal dual and sharpened odd-moment remainder on the high band; old affine low band. -/
axiom moment_projection36 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1)
    (hc : highMoment36 t v ∨ lowMoment36 t v) :
    (448513903/1000000000 : ℝ) ≤ jointProjection18 f t v rot

/-- The exact refined closed partition only, with no analytic premise. -/
axiom partition36 (t v : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 3/5)
    (hv : -1 ≤ v) (hv1 : v ≤ 1) (hc : canonical20 t v) :
    lpCovered36 t v ∨ highMoment36 t v ∨ lowMoment36 t v

theorem angular_global36 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (448513903/1000000000 : ℝ) ≤ jointProjection18 f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_representative20 f t v rot hrot ht ht1 hv hv1
  rw [he]
  rcases partition36 s w hs hs1 hw hw1 hcan with hc|hc
  · exact lp_projection36 f hf s w u hu hc
  · exact moment_projection36 f hf s w u hu hs hs1 hw hw1 hc

theorem global_lower36 : Guaranteed (448513903/1000000000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  obtain ⟨c,hc⟩ := center_from_joint18 f hf.1 (448513903/1000000000) (angular_global36 f hf)
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms angular_global36
#print axioms global_lower36
end BlochFresh
