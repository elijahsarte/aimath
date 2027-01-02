module

public import Goodman.Global.CollisionOrders
public import Goodman.Global.FiberMultiplicity

open scoped BigOperators Topology
open Filter
@[expose] public section
noncomputable section

namespace Goodman

/-- Finite distinct centers inside the enlarged disk have disjoint
    neighborhoods. Use strict Voronoi cells intersected with that disk. -/
theorem finite_centers_neighborhoods {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (hc : Function.Injective c) {R : ℝ} (hR : ∀ i, ‖c i‖ < R) :
    ∃ U : ι → Set ℂ, (∀ i, U i ∈ 𝓝 (c i)) ∧
      (∀ i z, z ∈ U i → ‖z‖ < R) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) := by
  let U : ι → Set ℂ := fun i => {z | ‖z‖ < R ∧ ∀ j, j ≠ i → dist z (c i) < dist z (c j)}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i
    have hball : ∀ᶠ z in 𝓝 (c i), ‖z‖ < R :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (hR i)
    have hnear : ∀ j, ∀ᶠ z in 𝓝 (c i), j ≠ i → dist z (c i) < dist z (c j) := by
      intro j
      by_cases he : j = i
      · exact Eventually.of_forall (fun _ hn => (hn he).elim)
      · have hp : 0 < dist (c i) (c j) := dist_pos.mpr (fun h => he (hc h).symm)
        have hmem : c i ∈ {z : ℂ | dist z (c i) < dist z (c j)} := by
          change dist (c i) (c i) < dist (c i) (c j)
          rw [dist_self]
          exact hp
        have ho : IsOpen {z : ℂ | dist z (c i) < dist z (c j)} :=
          isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
        filter_upwards [ho.mem_nhds hmem] with z hz _
        exact hz
    have hall := Filter.eventually_all.mpr hnear
    exact hball.and hall
  · intro i z hz
    exact hz.1
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact (lt_asymm (hi.2 j hij.symm)) (hj.2 i hij)

/-- At-most-p valence on an open disk excludes a constant germ at every
    interior point. Explicit equally spaced points avoid an infinite-set API. -/
theorem valence_no_constant_germ {p : ℕ} {R : ℝ} {f : ℂ → ℂ} {a v : ℂ}
    (hv : AtMostValentRadius p R f) (ha : ‖a‖ < R)
    (hconst : ∀ᶠ z in 𝓝 a, f z = v) : False := by
  have hball : {z : ℂ | ‖z‖ < R} ∈ 𝓝 a :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds ha
  have hnb : {z : ℂ | ‖z‖ < R ∧ f z = v} ∈ 𝓝 a := inter_mem hball hconst
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnb
  let d : ℝ := r / ((p+1 : ℕ) : ℝ)
  have hd : 0 < d := div_pos hr (by positivity)
  let z : Fin (p+1) → ℂ := fun i => a + ((d*(i.val : ℝ) : ℝ) : ℂ)
  have hz : ∀ i, z i ∈ Metric.ball a r := by
    intro i
    have hi : (i.val : ℝ) < ((p+1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
    have hstep : d*(i.val : ℝ) < r := by
      have he : d * ((p+1 : ℕ) : ℝ) = r := by
        dsimp [d]
        exact div_mul_cancel₀ r (by positivity)
      rw [← he]
      exact mul_lt_mul_of_pos_left hi hd
    rw [Metric.mem_ball, dist_eq_norm]
    have he : z i - a = ((d*(i.val : ℝ) : ℝ) : ℂ) := by dsimp [z]; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd.le (by positivity))]
    exact hstep
  have hi : Function.Injective z := by
    intro i j hij
    have he : ((d*(i.val : ℝ) : ℝ) : ℂ) = ((d*(j.val : ℝ) : ℝ) : ℂ) :=
      add_left_cancel hij
    have hr' : d*(i.val : ℝ) = d*(j.val : ℝ) := by exact_mod_cast he
    have hval : (i.val : ℝ) = (j.val : ℝ) := mul_left_cancel₀ hd.ne' hr'
    apply Fin.ext
    exact_mod_cast hval
  exact hv v z (fun i => (hsub (hz i)).1) (fun i => (hsub (hz i)).2) hi

/-- The collision certificate is incompatible with at-most-p valence if
    it contains p+1 entries, including repeated entries. The analytic
    limit may have critical points; their local order accounts for repeats. -/
theorem collision_certificate_impossible (p : ℕ) (f : ℂ → ℂ) (v : ℂ)
    (c : Fin (p+1) → ℂ) {t K : ℝ} (ht : 1 < t) (hK : 0 ≤ K)
    (hc : ∀ i, ‖c i‖ ≤ 1) (ha : AnalyticOnNhd ℂ f {z | ‖z‖ < t})
    (hv : AtMostValentRadius p t f)
    (hdom : ∀ z, ‖z‖ < t → ‖f z-v‖ ≤ K * ∏ i, ‖z-c i‖) : False := by
  classical
  let S := Finset.univ.image c
  let q : S → ℕ := fun x => analyticOrderNatAt (fun z => f z-v) x.val
  let s : S → Finset (Fin (p+1)) := fun x => Finset.univ.filter (fun i => c i = x.val)
  have hcent : ∀ x : S, ‖x.val‖ ≤ 1 := by
    intro x
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp x.property
    rw [← he]
    exact hc i
  have hct : ∀ x : S, ‖x.val‖ < t := fun x => lt_of_le_of_lt (hcent x) ht
  have han : ∀ x : S, AnalyticAt ℂ (fun z => f z-v) x.val :=
    fun x => (ha _ (hct x)).sub analyticAt_const
  have hfinite : ∀ x : S, analyticOrderAt (fun z => f z-v) x.val ≠ ⊤ := by
    intro x htop
    have he : ∀ᶠ z in 𝓝 x.val, f z = v := by
      filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz
      exact sub_eq_zero.mp hz
    exact valence_no_constant_germ hv (hct x) he
  have hspos : ∀ x : S, 0 < (s x).card := by
    intro x
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsle : ∀ x : S, (s x).card ≤ q x := by
    intro x
    exact collision_cluster_order f v c (s x) x.val ht hK hc (hcent x)
      (fun i hi => (Finset.mem_filter.mp hi).2) (han x) (hfinite x) hdom
  have hq : ∀ x : S, 0 < q x := fun x => lt_of_lt_of_le (hspos x) (hsle x)
  have ho : ∀ x : S, analyticOrderAt (fun z => f z-v) x.val = (q x : ENat) :=
    fun x => (Nat.cast_analyticOrderNatAt (hfinite x)).symm
  obtain ⟨U, hU, hinside, hdis⟩ := finite_centers_neighborhoods
    (fun x : S => x.val) Subtype.val_injective hct
  have hsum := finite_orders_le_valence p t f v (fun x : S => x.val) q U hv hq han ho hU hinside hdis
  have hcount : (p+1) = ∑ x : S, (s x).card := by
    have he := Finset.card_eq_sum_card_image c (Finset.univ : Finset (Fin (p+1)))
    change (p+1) = ∑ x : S, (Finset.univ.filter (fun i : Fin (p+1) => c i = x.val)).card
    have hcoe := Finset.sum_coe_sort S
      (fun b : ℂ => (Finset.univ.filter (fun i : Fin (p+1) => c i = b)).card)
    calc
      p+1 = ∑ b ∈ S, (Finset.univ.filter (fun i : Fin (p+1) => c i = b)).card := by
        simpa [S] using he
      _ = _ := hcoe.symm
  have hle : p+1 ≤ ∑ x : S, q x := by
    rw [hcount]
    exact Finset.sum_le_sum (fun x _ => hsle x)
  omega

end Goodman
end
end
