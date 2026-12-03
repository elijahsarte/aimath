module

public import Goodman.Global.CollisionFactors

open scoped BigOperators Topology
open Filter
@[expose] public section
noncomputable section

namespace Goodman

/-- A cluster of q coincident entries contributes an exact q-th power to the
    limiting product. Other entries need only be bounded, not separated. -/
theorem cluster_product_bound {m : ℕ} (c : Fin m → ℂ) (s : Finset (Fin m))
    (a z : ℂ) (R : ℝ) (hs : ∀ i ∈ s, c i = a)
    (hb : ∀ i, ‖z-c i‖ ≤ R) :
    (∏ i, ‖z-c i‖) ≤ ‖z-a‖ ^ s.card * R ^ (Finset.univ \ s).card := by
  classical
  have hsU : s ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
  have hsplit : (∏ i ∈ Finset.univ \ s, ‖z-c i‖) * (∏ i ∈ s, ‖z-c i‖) =
      ∏ i, ‖z-c i‖ := Finset.prod_sdiff hsU
  have hsame : (∏ i ∈ s, ‖z-c i‖) = ‖z-a‖ ^ s.card := by
    calc
      (∏ i ∈ s, ‖z-c i‖) = ∏ _i ∈ s, ‖z-a‖ := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [hs i hi]
      _ = _ := by simp
  have hrest : (∏ i ∈ Finset.univ \ s, ‖z-c i‖) ≤ R ^ (Finset.univ \ s).card := by
    calc
      (∏ i ∈ Finset.univ \ s, ‖z-c i‖) ≤ ∏ _i ∈ Finset.univ \ s, R :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg (z-c i)) (fun i _ => hb i)
      _ = _ := by simp
  rw [← hsplit, hsame, mul_comm]
  exact mul_le_mul_of_nonneg_left hrest (pow_nonneg (norm_nonneg _) _)

/-- A global product certificate gives a local power domination at every
    cluster. The disk bound t+1 replaces all factors outside that cluster. -/
theorem collision_cluster_domination {m : ℕ} (f : ℂ → ℂ) (v : ℂ)
    (c : Fin m → ℂ) (s : Finset (Fin m)) (a : ℂ) {t K : ℝ}
    (ht : 1 < t) (hK : 0 ≤ K) (hc : ∀ i, ‖c i‖ ≤ 1)
    (ha : ‖a‖ ≤ 1) (hs : ∀ i ∈ s, c i = a)
    (h : ∀ z, ‖z‖ < t → ‖f z-v‖ ≤ K * ∏ i, ‖z-c i‖) :
    ∀ᶠ z in 𝓝 a, ‖f z-v‖ ≤ (K*(t+1)^(Finset.univ \ s).card) * ‖z-a‖^s.card := by
  have hball : {z : ℂ | ‖z‖ < t} ∈ 𝓝 a := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt continuous_norm continuous_const
    · exact lt_of_le_of_lt ha ht
  filter_upwards [hball] with z hz
  have hz' : ‖z‖ < t := hz
  have hnorm : ∀ i, ‖z-c i‖ ≤ t+1 := by
    intro i
    have hb := norm_sub_le z (c i)
    linarith [hc i]
  calc
    ‖f z-v‖ ≤ K * ∏ i, ‖z-c i‖ := h z hz'
    _ ≤ K * (‖z-a‖^s.card * (t+1)^(Finset.univ \ s).card) :=
      mul_le_mul_of_nonneg_left (cluster_product_bound c s a z (t+1) hs hnorm) hK
    _ = _ := by ring

/-- A finite-order analytic germ cannot be dominated by a strictly higher
    power of the distance. Cancellation is only performed on the punctured
    neighborhood, where the canceled power is positive. -/
theorem order_ge_of_local_power_bound {F : ℂ → ℂ} {a : ℂ} {q : ℕ} {K : ℝ}
    (ha : AnalyticAt ℂ F a) (hfinite : analyticOrderAt F a ≠ ⊤)
    (hbound : ∀ᶠ z in 𝓝 a, ‖F z‖ ≤ K*‖z-a‖^q) :
    q ≤ analyticOrderNatAt F a := by
  let n := analyticOrderNatAt F a
  by_contra hnot
  have hnq : n < q := Nat.lt_of_not_ge hnot
  obtain ⟨g, hg, hg0, hfactor⟩ := ha.analyticOrderAt_ne_top.mp hfinite
  have hfac : ∀ᶠ z in 𝓝 a, F z = (z-a)^n*g z := by
    filter_upwards [hfactor] with z hz
    simpa only [smul_eq_mul] using hz
  let L : Filter ℂ := 𝓝[≠] a
  have hL : L ≤ 𝓝 a := nhdsWithin_le_nhds
  have hneq : ∀ᶠ z in L, z ≠ a := self_mem_nhdsWithin
  have hsmall : ∀ᶠ z in L, ‖g z‖ ≤ K*‖z-a‖^(q-n) := by
    filter_upwards [hbound.filter_mono hL, hfac.filter_mono hL, hneq] with z hb hf hz
    rw [hf, norm_mul, norm_pow] at hb
    have hpos : 0 < ‖z-a‖^n := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) _
    have he : q = n+(q-n) := by omega
    have heq : ‖z-a‖^q = ‖z-a‖^n * ‖z-a‖^(q-n) := by
      calc
        ‖z-a‖^q = ‖z-a‖^(n+(q-n)) := congrArg (fun k : ℕ => ‖z-a‖^k) he
        _ = _ := pow_add _ _ _
    rw [heq] at hb
    have hmul : ‖z-a‖^n * ‖g z‖ ≤ ‖z-a‖^n * (K*‖z-a‖^(q-n)) := by
      calc
        ‖z-a‖^n * ‖g z‖ ≤ K*(‖z-a‖^n*‖z-a‖^(q-n)) := hb
        _ = ‖z-a‖^n * (K*‖z-a‖^(q-n)) := by ring
    by_contra hbad
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hpos)
  have hleft : Tendsto (fun z => ‖g z‖) L (𝓝 ‖g a‖) :=
    hg.continuousAt.norm.tendsto.mono_left hL
  have hright0 : Tendsto (fun z : ℂ => K * ‖z-a‖^(q-n)) (𝓝 a)
      (𝓝 (K * ‖a-a‖^(q-n))) := by
    exact ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow (q-n))).continuousAt)
  have hright : Tendsto (fun z : ℂ => K * ‖z-a‖^(q-n)) L (𝓝 (0 : ℝ)) := by
    have hqn : q-n ≠ 0 := by omega
    simpa only [sub_self, norm_zero, zero_pow hqn, mul_zero] using hright0.mono_left hL
  have : NeBot L := by dsimp [L]; infer_instance
  have hz : ‖g a‖ ≤ 0 := le_of_tendsto_of_tendsto hleft hright hsmall
  exact hg0 (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

/-- Multiplicities recovered from the collision certificate at each cluster. -/
theorem collision_cluster_order {m : ℕ} (f : ℂ → ℂ) (v : ℂ)
    (c : Fin m → ℂ) (s : Finset (Fin m)) (a : ℂ) {t K : ℝ}
    (ht : 1 < t) (hK : 0 ≤ K) (hc : ∀ i, ‖c i‖ ≤ 1)
    (ha : ‖a‖ ≤ 1) (hs : ∀ i ∈ s, c i = a)
    (han : AnalyticAt ℂ (fun z => f z-v) a)
    (hfinite : analyticOrderAt (fun z => f z-v) a ≠ ⊤)
    (h : ∀ z, ‖z‖ < t → ‖f z-v‖ ≤ K * ∏ i, ‖z-c i‖) :
    s.card ≤ analyticOrderNatAt (fun z => f z-v) a :=
  order_ge_of_local_power_bound han hfinite (collision_cluster_domination f v c s a ht hK hc ha hs h)

end Goodman
end
end
