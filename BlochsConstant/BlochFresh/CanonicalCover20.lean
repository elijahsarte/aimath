module

public import BlochFresh.JointCover19

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Choose the pair of consecutive atoms separated by the shortest gap.
    The algebraic condition is the triple-angle formula for that choice. -/
def canonical20 (t v : ℝ) : Prop := (3-t^2)*t^2*|v| ≤ 1-3*t^2

/-- Pure geometry of three balanced unit vectors, including the antipodal
    degeneracies. The projection of the same map is unchanged by permutation
    and reparametrization of the weighted triple. See RESEARCH20.md. -/
axiom canonical_representative20 (f : ℂ → ℂ) (t v : ℝ) (rot : ℂ)
    (hrot : ‖rot‖ = 1) (ht : 0 ≤ t) (ht1 : t ≤ 3/5)
    (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    ∃ (s w : ℝ) (u : ℂ), ‖u‖ = 1 ∧ 0 ≤ s ∧ s ≤ 3/5 ∧ -1 ≤ w ∧ w ≤ 1 ∧
      canonical20 s w ∧ jointProjection18 f t v rot = jointProjection18 f s w u

/-- The canonical condition is preserved when moving to a smaller
    nonnegative pair of parameters. This justifies exact rectangle exclusion. -/
theorem canonical_downward20 (a t c v : ℝ) (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ 3/5) (hc : 0 ≤ c) (hcv : c ≤ |v|)
    (h : canonical20 t v) : (3-a^2)*a^2*c ≤ 1-3*a^2 := by
  have hsq : a^2 ≤ t^2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hat) (add_nonneg (le_trans ha hat) ha)
    nlinarith only [hprod]
  have hb : 0 ≤ 3-a^2-t^2 := by
    have ht0 : 0 ≤ t := le_trans ha hat
    have ht2 : t^2 ≤ (3/5 : ℝ)^2 := by
      have hp := mul_nonneg (sub_nonneg.mpr ht) (add_nonneg (by norm_num : (0 : ℝ) ≤ 3/5) ht0)
      nlinarith only [hp]
    nlinarith only [hsq,ht2]
  have hmono : (3-a^2)*a^2 ≤ (3-t^2)*t^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hsq) hb
    nlinarith only [hp]
  have hnon : 0 ≤ (3-t^2)*t^2 := by
    have h1 : 0 ≤ 3-t^2 := by nlinarith only [hb, sq_nonneg a]
    exact mul_nonneg h1 (sq_nonneg t)
  have h1 := mul_le_mul_of_nonneg_right hmono hc
  have h2 := mul_le_mul_of_nonneg_left hcv hnon
  unfold canonical20 at h
  have h3 : 1-3*t^2 ≤ 1-3*a^2 := by linarith only [hsq]
  exact le_trans h1 (le_trans h2 (le_trans h h3))

/-- Exact scalar endpoint interpolation. Completing the square gives the
    same lower expression used for interior quadratic minima in angular20.py. -/
theorem quadratic_vertex20 (l d k x : ℝ) (hk : 0 < k) :
    l-d^2/(4*k) ≤ l+d*x+k*x^2 := by
  have hp := sq_nonneg (2*k*x+d)
  have hden : 0 < 4*k := by positivity
  have hq : -(d*x+k*x^2) ≤ d^2/(4*k) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hp]
  linarith only [hq]

def canonicalCells20Part0 : List (ℝ × ℝ × ℝ × ℝ) := [
  (1/40, 7/80, 4/5, 17/20),
  (1/40, 11/40, 0, 1/2),
  (1/40, 3/10, 1/2, 7/10),
  (1/40, 2/5, 7/10, 4/5),
  (1/32, 7/80, 17/20, 9/10),
  (7/80, 13/40, 4/5, 9/10),
  (11/40, 3/10, 1/4, 1/2),
  (11/40, 5/16, 3/20, 1/4),
  (11/40, 27/80, 0, 1/10),
  (11/40, 7/20, 1/10, 3/20),
  (3/10, 13/40, 1/4, 3/8),
  (3/10, 27/80, 3/8, 2/5),
  (3/10, 7/20, 2/5, 7/10),
  (5/16, 13/40, 9/40, 1/4),
  (5/16, 27/80, 7/40, 9/40),
  (5/16, 7/20, 3/20, 7/40),
  (27/80, 7/20, 9/40, 1/4),
  (27/80, 3/8, 1/20, 1/10),
  (27/80, 3/5, 0, 1/20),
  (7/20, 29/80, 17/20, 7/8),
  (29/80, 3/8, 3/20, 1/4),
  (29/80, 3/8, 7/8, 9/10),
  (2/5, 33/80, 11/20, 3/5),
  (2/5, 17/40, 9/10, 19/20),
  (17/40, 21/40, 1/20, 3/40),
  (7/16, 9/20, 3/40, 1/10),
  (19/40, 21/40, 3/40, 1/10),
  (1/2, 11/20, 1/8, 3/20),
  (1/2, 23/40, 1/10, 1/8),
  (21/40, 11/20, 3/20, 1/5),
  (21/40, 3/5, 1/20, 1/10)
]

def canonicalCells20 : List (ℝ × ℝ × ℝ × ℝ) := canonicalCells20Part0

def canonicalCovered20 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ canonicalCells20 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

/-- Exact rational corner duals and endpoint-aware interpolation, for
    the specified union of cells only. -/
axiom canonical_boxes20 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : canonicalCovered20 t v) :
    (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

/-- The only remaining lower-bound obligation is the away-coefficient
    canonical angular region not already certified. The near branch,
    degenerate measures, and noncanonical triples are handled separately. -/
theorem lower_from_canonical_remainder20
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f → (8/5 : ℝ) ≤ ‖a3Coeff16 f‖ →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → 0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      canonical20 t v → ¬canonicalCovered20 t v → ¬(t = 0 ∨ |v| = 1) →
      targetLower17 ≤ jointProjection18 f t v rot) : Guaranteed targetLower17 := by
  apply lower_from_away17
  intro f hf haway r hr hlt
  have h : ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 →
      0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 → targetLower17 ≤ jointProjection18 f t v rot := by
    intro t v rot hrot ht ht1 hv hv1
    obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_representative20 f t v rot hrot ht ht1 hv hv1
    rw [he]
    by_cases hc : canonicalCovered20 s w
    · exact le_trans wide_target19.le (canonical_boxes20 f hf s w u hu hc)
    · by_cases hb : s = 0 ∨ |w| = 1
      · exact le_trans joint_target_small18.le (joint_antipodal18 f hf s w u hu hs hs1 hw hw1 hb)
      · exact rest f hf haway s w u hu hs hs1 hw hw1 hcan hc hb
  obtain ⟨c,hc⟩ := center_from_joint18 f hf.1 targetLower17 h
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms canonical_downward20
#print axioms quadratic_vertex20
#print axioms lower_from_canonical_remainder20
end BlochFresh
