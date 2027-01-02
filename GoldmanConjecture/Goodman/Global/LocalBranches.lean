module

public import Goodman.Global.PolynomialFibers

open scoped BigOperators Topology
open Filter Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Every nonzero complex value has exactly degree-many distinct power roots;
    all of them are small whenever the target is small. -/
theorem small_power_fiber (q : ℕ) (hq : 0 < q) (y : ℂ) (hy : y ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hyδ : ‖y‖ < δ^q) :
    ∃ u : Fin q → ℂ, Function.Injective u ∧ ∀ i, u i ^ q = y ∧ ‖u i‖ < δ := by
  have hcast : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  obtain ⟨u, hu, he⟩ := enumerate_separable_fiber (X^q : Polynomial ℂ) y q
    (by simp) (Polynomial.separable_X_pow_sub_C y hcast hy)
  refine ⟨u, hu, fun i => ?_⟩
  have hi : u i ^ q = y := by simpa only [Polynomial.eval_pow, Polynomial.eval_X] using he i
  refine ⟨hi, ?_⟩
  by_contra hn
  have hh := pow_le_pow_left₀ hδ.le (le_of_not_gt hn) q
  have hnrm : ‖u i‖^q = ‖y‖ := by rw [← norm_pow, hi]
  rw [hnrm] at hh
  exact (not_lt_of_ge hh) hyδ

/-- Normalize a nonvanishing analytic factor at c and take its local q-th
    root. The coordinate is analytic, centered at zero, with derivative 1.
    The equality of powers does not rely on choosing an inverse branch of f. -/
theorem analytic_local_power_coordinate {f g : ℂ → ℂ} {c v : ℂ} {q : ℕ}
    (hq : 0 < q) (hg : AnalyticAt ℂ g c) (hg0 : g c ≠ 0)
    (he : ∀ᶠ z in 𝓝 c, f z - v = (z-c)^q * g z) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ h c = 0 ∧ HasDerivAt h 1 c ∧
      (∀ᶠ z in 𝓝 c, f z - v = g c * h z ^ q) := by
  let a : ℂ → ℂ := fun z => g z / g c
  have ha : AnalyticAt ℂ a c := hg.div analyticAt_const hg0
  have ha1 : a c = 1 := div_self hg0
  let b : ℂ → ℂ := fun z => a z ^ ((q : ℂ)⁻¹)
  have hb : AnalyticAt ℂ b c := ha.cpow analyticAt_const (by rw [ha1]; exact Complex.one_mem_slitPlane)
  have hb1 : b c = 1 := by change a c ^ ((q : ℂ)⁻¹) = 1; rw [ha1, Complex.one_cpow]
  let h : ℂ → ℂ := fun z => (z-c) * b z
  have hh : AnalyticAt ℂ h c := (analyticAt_id.sub analyticAt_const).mul hb
  have hd : HasDerivAt h 1 c := by
    have hdlin : HasDerivAt (fun z : ℂ => z-c) 1 c := by
      simpa only [id_eq] using (hasDerivAt_id c).sub_const c
    have hd0 : HasDerivAt (fun z : ℂ => (z-c)*b z)
        (1 * b c + (c-c) * deriv b c) c :=
      hdlin.fun_mul hb.differentiableAt.hasDerivAt
    simpa only [h, hb1, one_mul, sub_self, zero_mul, add_zero] using hd0
  refine ⟨h, hh, by simp [h], hd, ?_⟩
  filter_upwards [he] with z hz
  have hpow : b z ^ q = a z := Complex.cpow_nat_inv_pow (a z) (Nat.ne_of_gt hq)
  rw [hz]
  change (z-c)^q * g z = g c * ((z-c)*b z)^q
  rw [mul_pow, hpow]
  have hcancel : g c * a z = g z := by
    change g c * (g z / g c) = g z
    rw [div_eq_mul_inv]
    calc
      g c * (g z * (g c)⁻¹) = g z * (g c * (g c)⁻¹) := by ring
      _ = g z := by rw [mul_inv_cancel₀ hg0, mul_one]
  calc
    (z-c)^q * g z = (z-c)^q * (g c * a z) := by rw [hcancel]
    _ = g c * ((z-c)^q * a z) := by ring

/-- A power coordinate provides q distinct preimages of every sufficiently
    close nonzero perturbation of the value, inside ANY given neighborhood.
    The size of the perturbation is independent of the choice of its phase. -/
theorem local_power_coordinate_fibers {f h : ℂ → ℂ} {c v A : ℂ} {q : ℕ}
    (hq : 0 < q) (hA : A ≠ 0) (hh : AnalyticAt ℂ h c) (hzero : h c = 0)
    (hd : HasDerivAt h 1 c) (he : ∀ᶠ z in 𝓝 c, f z - v = A * h z ^ q)
    {U : Set ℂ} (hU : U ∈ 𝓝 c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℂ, w ≠ v → ‖w-v‖ < ε →
      ∃ z : Fin q → ℂ, Function.Injective z ∧ ∀ i, z i ∈ U ∧ f (z i) = w := by
  classical
  let V : Set ℂ := U ∩ {z | f z - v = A * h z ^ q}
  have hV : V ∈ 𝓝 c := Filter.inter_mem hU he
  have hstrict : HasStrictDerivAt h 1 c := by
    have hs := hh.hasStrictDerivAt
    rw [hd.deriv] at hs
    exact hs
  have hmap : Filter.map h (𝓝 c) = 𝓝 (h c) := hstrict.map_nhds_eq one_ne_zero
  have himage : h '' V ∈ 𝓝 (0 : ℂ) := by
    rw [← hzero, ← hmap]
    change h ⁻¹' (h '' V) ∈ 𝓝 c
    exact Filter.mem_of_superset hV (fun z hz => ⟨z, hz, rfl⟩)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp himage
  refine ⟨‖A‖ * δ^q, mul_pos (norm_pos_iff.mpr hA) (pow_pos hδ _), ?_⟩
  intro w hw hwsmall
  let y := (w-v)/A
  have hy : y ≠ 0 := div_ne_zero (sub_ne_zero.mpr hw) hA
  have hsmall : ‖y‖ < δ^q := by
    change ‖(w-v)/A‖ < δ^q
    rw [norm_div]
    apply (div_lt_iff₀ (norm_pos_iff.mpr hA)).2
    rw [mul_comm]
    exact hwsmall
  obtain ⟨u, hu, hup⟩ := small_power_fiber q hq y hy hδ hsmall
  have hex : ∀ i, ∃ z ∈ V, h z = u i := by
    intro i
    apply hδsub
    simpa only [Metric.mem_ball, dist_zero_right] using (hup i).2
  choose z hz hzEq using hex
  refine ⟨z, ?_, ?_⟩
  · intro i j hij
    apply hu
    rw [← hzEq i, ← hzEq j, hij]
  · intro i
    have hmem : z i ∈ U ∧ f (z i) - v = A * h (z i)^q := hz i
    refine ⟨hmem.1, ?_⟩
    have hv := hmem.2
    rw [hzEq i, (hup i).1] at hv
    have hcancel : A*y = w-v := by
      change A*((w-v)/A) = w-v
      rw [div_eq_mul_inv]
      calc
        A * ((w-v)*A⁻¹) = (w-v)*(A*A⁻¹) := by ring
        _ = w-v := by rw [mul_inv_cancel₀ hA, mul_one]
    rw [hcancel] at hv
    linear_combination hv

/-- Analytic vanishing order gives actual distinct nearby preimages, not
    just roots counted with multiplicities. -/
theorem finite_order_nearby_fibers {f : ℂ → ℂ} {c v : ℂ} {q : ℕ}
    (hq : 0 < q) (ha : AnalyticAt ℂ (fun z => f z-v) c)
    (ho : analyticOrderAt (fun z => f z-v) c = (q : ENat))
    {U : Set ℂ} (hU : U ∈ 𝓝 c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℂ, w ≠ v → ‖w-v‖ < ε →
      ∃ z : Fin q → ℂ, Function.Injective z ∧ ∀ i, z i ∈ U ∧ f (z i) = w := by
  obtain ⟨g, hg, hg0, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  have hfactor : ∀ᶠ z in 𝓝 c, f z-v = (z-c)^q * g z := by
    filter_upwards [he] with z hz
    simpa only [smul_eq_mul] using hz
  obtain ⟨h, hh, hzero, hd, hp⟩ := analytic_local_power_coordinate hq hg hg0 hfactor
  exact local_power_coordinate_fibers hq hg0 hh hzero hd hp hU

end Goodman
end
end
