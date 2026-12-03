module

public import Goodman.Global.PowerFiberCount
public import Goodman.Global.CollisionContradiction

open scoped BigOperators Topology
open Filter
@[expose] public section
noncomputable section

namespace Goodman

/-- Power precomposition cannot decrease valence, including the zero fiber. -/
theorem power_precomp_valence_mono {p m : ℕ} {g : ℂ → ℂ} (hm : 0 < m)
    (hv : AtMostValent p (fun z => g (z^m))) : AtMostValent p g := by
  intro w a ha he hi
  let r : Fin (p+1) → ℂ := fun i => a i ^ ((m : ℂ)⁻¹)
  have hr : ∀ i, r i ^ m = a i := fun i => Complex.cpow_nat_inv_pow (a i) (Nat.ne_of_gt hm)
  apply hv w r
  · intro i
    change ‖r i‖ < 1
    by_contra hn
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_gt hn) m
    rw [one_pow, ← norm_pow, hr i] at hh
    exact (not_lt_of_ge hh) (ha i)
  · intro i
    change g (r i ^ m) = w
    rw [hr i]
    exact he i
  · intro i j hij
    apply hi
    rw [← hr i, ← hr j, hij]

/-- For analytic functions, all fibers of g can be perturbed away from the
    exceptional powered value zero. Hence g(z^m) having valence at most p
    forces g to have valence at most q whenever p < (q+1)*m.
    This proof does not use a bound on polynomial degree. -/
theorem analytic_power_precomp_valence_descent {p q m : ℕ} {g : ℂ → ℂ}
    (hm : 0 < m) (hp : p < (q+1)*m) (hg : AnalyticOnNhd ℂ g disk)
    (hv : AtMostValent p (fun z => g (z^m))) : AtMostValent q g := by
  classical
  intro w a ha he hi
  have hvG := power_precomp_valence_mono hm hv
  obtain ⟨U,hU,hinside,hdis⟩ := finite_centers_neighborhoods a hi (fun i => show ‖a i‖ < 1 from ha i)
  let ord : Fin (q+1) → ℕ := fun i => analyticOrderNatAt (fun z => g z-w) (a i)
  have han : ∀ i, AnalyticAt ℂ (fun z => g z-w) (a i) := fun i => (hg _ (ha i)).sub analyticAt_const
  have hfin : ∀ i, analyticOrderAt (fun z => g z-w) (a i) ≠ ⊤ := by
    intro i ht
    have heq : ∀ᶠ z in 𝓝 (a i), g z = w := by
      filter_upwards [analyticOrderAt_eq_top.mp ht] with z hz
      exact sub_eq_zero.mp hz
    exact valence_no_constant_germ (R := 1) hvG (ha i) heq
  have hord : ∀ i, analyticOrderAt (fun z => g z-w) (a i) = (ord i : ENat) :=
    fun i => (Nat.cast_analyticOrderNatAt (hfin i)).symm
  have hpos : ∀ i, 0 < ord i := by
    intro i
    by_contra hn
    have hz : ord i = 0 := by omega
    have hne := (han i).analyticOrderAt_ne_zero.mpr (sub_eq_zero.mpr (he i))
    apply hne
    rw [hord i,hz]
    simp
  choose ε hε hloc using (fun i => finite_order_nearby_fibers (hpos i) (han i) (hord i) (hU i))
  obtain ⟨r,hr,hle⟩ := finite_positive_radius Finset.univ ε (fun i _ => hε i)
  obtain ⟨d,hd0,hd,havoid⟩ := exists_small_avoiding {g 0-w} r hr
  let v := w+d
  have hvw : v ≠ w := by
    intro h
    have hz : d = 0 := by dsimp [v] at h; linear_combination h
    rw [hz,norm_zero] at hd0
    exact (lt_irrefl 0) hd0
  have hv0 : v ≠ g 0 := by
    intro h
    have hz : d = g 0-w := by dsimp [v] at h; linear_combination h
    exact havoid (by simp [hz])
  have hdist : ‖v-w‖ = ‖d‖ := by
    have h : v-w=d := by dsimp [v]; ring
    rw [h]
  have hex : ∀ i, ∃ z : Fin (ord i) → ℂ, Function.Injective z ∧ ∀ j, z j ∈ U i ∧ g (z j) = v := by
    intro i
    apply hloc i v hvw
    rw [hdist]
    exact lt_of_lt_of_le hd (hle i (Finset.mem_univ i))
  have hex' : ∀ i, ∃ z : Fin (ord i) → ℂ, ∀ j, z j ∈ U i ∧ g (z j) = v := by
    intro i
    obtain ⟨z,_,hz⟩ := hex i
    exact ⟨z,hz⟩
  choose z hz using hex'
  let u : Fin (q+1) → ℂ := fun i => z i ⟨0,hpos i⟩
  have huI : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hui : u i ∈ U i := (hz i ⟨0,hpos i⟩).1
    have huj : u j ∈ U j := (hz j ⟨0,hpos j⟩).1
    exact Set.disjoint_left.mp (hdis i j hne) hui (hij.symm ▸ huj)
  have hu : ∀ i, u i ≠ 0 ∧ ‖u i‖ < 1 := by
    intro i
    refine ⟨?_,hinside i _ (hz i ⟨0,hpos i⟩).1⟩
    intro hzero
    have hh : g (u i) = v := (hz i ⟨0,hpos i⟩).2
    rw [hzero] at hh
    exact hv0 hh.symm
  have hcount := power_fiber_count hm hv u huI hu v (by
    intro i x hx
    rw [hx]
    exact (hz i ⟨0,hpos i⟩).2)
  omega

/-- The saturated pure-power case reduces to a one-valent function. -/
theorem analytic_power_precomp_univalent {m : ℕ} {g : ℂ → ℂ} (hm : 0 < m)
    (hg : AnalyticOnNhd ℂ g disk) (hv : AtMostValent m (fun z => g (z^m))) :
    AtMostValent 1 g := by
  apply analytic_power_precomp_valence_descent hm (q := 1) _ hg hv
  omega

end Goodman
end
end
