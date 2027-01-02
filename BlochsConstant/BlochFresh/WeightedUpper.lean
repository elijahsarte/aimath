module

public import BlochFresh.HyperbolicReduction
public import BlochFresh.BarrierTriangles

@[expose] public section
open Set
open scoped ComplexConjugate
noncomputable section
namespace BlochFresh

/-- Normalize at any regular point, without assuming a global weighted maximum.
    This is useful for an upper witness: a single certified large derivative
    already suffices. -/
theorem normalize_at_regular_point {H : ℂ → ℂ} {a : ℂ} (ha : a ∈ unitDisk)
    (hH : DifferentiableOn ℂ H unitDisk) (hd : deriv H a ≠ 0) :
    ∃ (F T : ℂ → ℂ) (d : ℂ), Normalized F ∧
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
  refine ⟨F,T,d,⟨fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩,
    fun z hz => (hTd z hz).differentiableAt.differentiableWithinAt, hm, ?_, hnorm⟩
  · change (H (T 0)-H a)/d = 0
    rw [hT0, sub_self, zero_div]
  · rw [(hdiff 0 h0).deriv, hT0, hD0]
    exact div_self hd'
  · intro z _
    dsimp [F]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd']
    ring

/-- A raw map's radius cap divides by its weighted derivative at any point.
    No maximizer or global upper bound on that derivative is necessary. -/
theorem upper_from_weighted_derivative {H : ℂ → ℂ} {a : ℂ} {R N : ℝ}
    (ha : a ∈ unitDisk) (hH : DifferentiableOn ℂ H unitDisk)
    (hN : 0 < N) (hcap : RadiusCap H R)
    (hweight : N ≤ (1-‖a‖^2)*‖deriv H a‖) : UpperWitness (R/N) := by
  have hd : deriv H a ≠ 0 := by
    intro he
    rw [he, norm_zero, mul_zero] at hweight
    linarith
  obtain ⟨F,T,d,hF,hT,hm,he,hn⟩ := normalize_at_regular_point ha hH hd
  have hscale : N ≤ ‖d‖ := by rwa [hn]
  have hdp : 0 < ‖d‖ := lt_of_lt_of_le hN hscale
  have hd0 : d ≠ 0 := norm_pos_iff.mp hdp
  refine ⟨F,hF,?_⟩
  intro r hr
  have hpos := mul_pos hdp hr.1
  have hraw : Schlicht H (‖d‖*r) :=
    schlicht_transfer_similarity hT hm he hd0 hpos le_rfl hr
  apply (le_div_iff₀ hN).mpr
  calc
    r*N ≤ r*‖d‖ := mul_le_mul_of_nonneg_left hscale hr.1.le
    _ = ‖d‖*r := mul_comm _ _
    _ ≤ R := hcap _ hraw

/-- A power differential equation can certify every preimage of each zero of
    its target-side factor as ramified. Merely finding some critical points
    would not suffice. -/
theorem barrier_of_differential_identity {H P A : ℂ → ℂ} {n : ℕ}
    (_hn : 0 < n) (he : ∀ z ∈ unitDisk, (deriv H z)^n = A z * P (H z))
    {w : ℂ} (hw : P w = 0) : BranchBarrier H w := by
  intro z hz hzw
  have h := he z hz
  rw [hzw, hw, mul_zero] at h
  by_contra hne
  exact (pow_ne_zero n hne) h

theorem raw_lattice_radius_cap {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f unitDisk) (hR : 0 ≤ R)
    (a b o offset : ℂ) (hd : a.re*b.im-a.im*b.re ≠ 0)
    (h0 : dist o 0 ≤ R) (ha : dist o a ≤ R) (hb : dist o b ≤ R)
    (barrier : ∀ m n : ℤ, BranchBarrier f (offset+(m : ℂ)*a+(n : ℂ)*b)) : RadiusCap f R := by
  apply barrier_net_cap hf
  intro p
  obtain ⟨x,y,hxy⟩ := lattice_coordinates a b (p-offset) hd
  let m : ℤ := ⌊x⌋
  let n : ℤ := ⌊y⌋
  let u : ℝ := x-(m : ℝ)
  let v : ℝ := y-(n : ℝ)
  let q : ℂ := offset+(m : ℂ)*a+(n : ℂ)*b
  have hu : 0 ≤ u := sub_nonneg.mpr (Int.floor_le x)
  have hv : 0 ≤ v := sub_nonneg.mpr (Int.floor_le y)
  have hu1 : u ≤ 1 := by
    change x - (⌊x⌋ : ℝ) ≤ 1
    apply sub_le_iff_le_add.mpr
    linarith only [Int.lt_floor_add_one x]
  have hv1 : v ≤ 1 := by
    change y - (⌊y⌋ : ℝ) ≤ 1
    apply sub_le_iff_le_add.mpr
    linarith only [Int.lt_floor_add_one y]
  have hp : p = q+(u : ℂ)*a+(v : ℂ)*b := by
    dsimp [q,u,v]
    push_cast
    linear_combination hxy
  have hq : BranchBarrier f q := barrier m n
  have hqa : BranchBarrier f (q+a) := by
    have he : offset+((m+1 : ℤ) : ℂ)*a+((n : ℤ) : ℂ)*b = q+a := by
      dsimp [q]
      push_cast
      ring
    rw [← he]
    exact barrier (m+1) (n)
  have hqb : BranchBarrier f (q+b) := by
    have he : offset+((m : ℤ) : ℂ)*a+((n+1 : ℤ) : ℂ)*b = q+b := by
      dsimp [q]
      push_cast
      ring
    rw [← he]
    exact barrier (m) (n+1)
  have hqab : BranchBarrier f (q+a+b) := by
    have he : offset+((m+1 : ℤ) : ℂ)*a+((n+1 : ℤ) : ℂ)*b = q+a+b := by
      dsimp [q]
      push_cast
      ring
    rw [← he]
    exact barrier (m+1) (n+1)
  by_cases huv : u+v ≤ 1
  · have hnear := triangle_near_vertex 0 a b o u v R hu hv huv hR h0 ha hb
    change dist (0+(u : ℂ)*(a-0)+(v : ℂ)*(b-0)) 0 ≤ R ∨
      dist (0+(u : ℂ)*(a-0)+(v : ℂ)*(b-0)) a ≤ R ∨
      dist (0+(u : ℂ)*(a-0)+(v : ℂ)*(b-0)) b ≤ R at hnear
    have he : 0+(u : ℂ)*(a-0)+(v : ℂ)*(b-0) = p-q := by rw [hp]; ring
    rw [he] at hnear
    rcases hnear with h | h | h
    · refine ⟨q,hq,?_⟩
      rw [dist_comm q p, dist_eq_norm]
      simpa only [dist_eq_norm, sub_zero] using h
    · refine ⟨q+a,hqa,?_⟩
      rw [dist_comm (q+a) p, dist_eq_norm]
      rw [dist_eq_norm] at h
      have hEq : p-(q+a) = p-q-a := by ring
      rw [hEq]
      exact h
    · refine ⟨q+b,hqb,?_⟩
      rw [dist_comm (q+b) p, dist_eq_norm]
      rw [dist_eq_norm] at h
      have hEq : p-(q+b) = p-q-b := by ring
      rw [hEq]
      exact h
  · have hu' : 0 ≤ 1-u := by linarith
    have hv' : 0 ≤ 1-v := by linarith
    have hs' : (1-u)+(1-v) ≤ 1 := by linarith
    have hnear := triangle_near_vertex 0 a b o (1-u) (1-v) R hu' hv' hs' hR h0 ha hb
    change dist (0+((1-u : ℝ) : ℂ)*(a-0)+((1-v : ℝ) : ℂ)*(b-0)) 0 ≤ R ∨
      dist (0+((1-u : ℝ) : ℂ)*(a-0)+((1-v : ℝ) : ℂ)*(b-0)) a ≤ R ∨
      dist (0+((1-u : ℝ) : ℂ)*(a-0)+((1-v : ℝ) : ℂ)*(b-0)) b ≤ R at hnear
    have he : 0+((1-u : ℝ) : ℂ)*(a-0)+((1-v : ℝ) : ℂ)*(b-0) = q+a+b-p := by
      rw [hp]
      push_cast
      ring
    rw [he] at hnear
    rcases hnear with h | h | h
    · exact ⟨q+a+b,hqab,by simpa only [dist_eq_norm,sub_zero] using h⟩
    · refine ⟨q+b,hqb,?_⟩
      rw [dist_eq_norm] at h ⊢
      have hEq : q+b-p = q+a+b-p-a := by ring
      rw [hEq]
      exact h
    · refine ⟨q+a,hqa,?_⟩
      rw [dist_eq_norm] at h ⊢
      have hEq : q+a-p = q+a+b-p-b := by ring
      rw [hEq]
      exact h

/-- Full bridge from a periodic target-side differential identity, lattice
    geometry, and one pointwise derivative lower bound to a global upper witness.
    The analytic construction of H and verification of its equation remain
    necessary; no existence of a solution is postulated. -/
theorem upper_from_lattice_identity {H P A : ℂ → ℂ} {n : ℕ}
    {z₀ a b o offset : ℂ} {R N : ℝ}
    (hz : z₀ ∈ unitDisk) (hH : DifferentiableOn ℂ H unitDisk)
    (hR : 0 ≤ R) (hN : 0 < N)
    (hweight : N ≤ (1-‖z₀‖^2)*‖deriv H z₀‖)
    (hd : a.re*b.im-a.im*b.re ≠ 0)
    (h0 : dist o 0 ≤ R) (ha : dist o a ≤ R) (hb : dist o b ≤ R)
    (hn : 0 < n) (he : ∀ z ∈ unitDisk, (deriv H z)^n = A z * P (H z))
    (hzeros : ∀ m k : ℤ, P (offset+(m : ℂ)*a+(k : ℂ)*b) = 0) :
    UpperWitness (R/N) := by
  apply upper_from_weighted_derivative hz hH hN _ hweight
  exact raw_lattice_radius_cap hH hR a b o offset hd h0 ha hb
    (fun m k => barrier_of_differential_identity hn he (hzeros m k))

#print axioms normalize_at_regular_point
#print axioms upper_from_weighted_derivative
#print axioms barrier_of_differential_identity
#print axioms raw_lattice_radius_cap
#print axioms upper_from_lattice_identity
end BlochFresh
