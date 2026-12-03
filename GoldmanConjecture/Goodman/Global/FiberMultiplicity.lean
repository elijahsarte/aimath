module

public import Goodman.Global.LocalBranches
public import Goodman.Global.RadialReduction

open scoped BigOperators Topology
open Filter
@[expose] public section
noncomputable section

namespace Goodman

/-- Choose a uniform positive perturbation radius across finitely many
    local inverse-power coordinates. -/
theorem finite_positive_radius {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (he : ∀ i ∈ s, 0 < ε i) : ∃ r : ℝ, 0 < r ∧ ∀ i ∈ s, r ≤ ε i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s _ha ih =>
    obtain ⟨r, hr, hle⟩ := ih (fun i hi => he i (Finset.mem_insert_of_mem hi))
    have ha0 := he a (Finset.mem_insert_self a s)
    refine ⟨min r (ε a), lt_min hr ha0, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · rw [h]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle i h)

/-- Separate local fibers can be joined into one fiber indexed by a dependent
    sum. Each component is injective; disjoint sets exclude cross-collisions. -/
theorem disjoint_fiber_union {ι : Type*} (q : ι → ℕ)
    (U : ι → Set ℂ) (f : ℂ → ℂ) (w : ℂ)
    (hdis : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hf : ∀ i, ∃ z : Fin (q i) → ℂ, Function.Injective z ∧
      ∀ j, z j ∈ U i ∧ f (z j) = w) :
    ∃ z : (Σ i, Fin (q i)) → ℂ, Function.Injective z ∧
      ∀ j, z j ∈ U j.1 ∧ f (z j) = w := by
  classical
  choose x hx hxf using hf
  let z : (Σ i, Fin (q i)) → ℂ := fun j => x j.1 j.2
  refine ⟨z, ?_, fun j => hxf j.1 j.2⟩
  intro a b hab
  rcases a with ⟨i,k⟩
  rcases b with ⟨j,l⟩
  have he : x i k = x j l := hab
  by_cases hij : i = j
  · subst j
    have hkl := hx i he
    subst l
    rfl
  · have hnot : x i k ∉ U j := fun hm => Set.disjoint_left.mp (hdis i j hij) (hxf i k).1 hm
    exact (hnot (he.symm ▸ (hxf j l).1)).elim

/-- The sum of finite vanishing orders at distinct centers with disjoint
    interior neighborhoods is bounded by the valence. This uses actual
    distinct preimages of a single perturbed value, not a redefinition of
    valence that counts roots with multiplicity. -/
theorem finite_orders_le_valence {ι : Type*} [Fintype ι] (p : ℕ) (R : ℝ)
    (f : ℂ → ℂ) (v : ℂ) (c : ι → ℂ) (q : ι → ℕ) (U : ι → Set ℂ)
    (hv : AtMostValentRadius p R f) (hq : ∀ i, 0 < q i)
    (ha : ∀ i, AnalyticAt ℂ (fun z => f z-v) (c i))
    (ho : ∀ i, analyticOrderAt (fun z => f z-v) (c i) = (q i : ENat))
    (hU : ∀ i, U i ∈ 𝓝 (c i))
    (hinside : ∀ i z, z ∈ U i → ‖z‖ < R)
    (hdis : ∀ i j, i ≠ j → Disjoint (U i) (U j)) : ∑ i, q i ≤ p := by
  classical
  have hex := fun i => finite_order_nearby_fibers (hq i) (ha i) (ho i) (hU i)
  choose ε hε hloc using hex
  obtain ⟨r, hr, hle⟩ := finite_positive_radius Finset.univ ε (fun i _ => hε i)
  obtain ⟨d, hd0, hd, _⟩ := exists_small_avoiding ∅ r hr
  let w := v+d
  have hw : w ≠ v := by
    intro he
    have hd' : d = 0 := by
      dsimp [w] at he
      linear_combination he
    rw [hd', norm_zero] at hd0
    exact (lt_irrefl 0) hd0
  have hdist : ‖w-v‖ = ‖d‖ := by
    have he : w-v = d := by dsimp [w]; ring
    rw [he]
  have hf : ∀ i, ∃ z : Fin (q i) → ℂ, Function.Injective z ∧
      ∀ j, z j ∈ U i ∧ f (z j) = w := by
    intro i
    apply hloc i w hw
    rw [hdist]
    exact lt_of_lt_of_le hd (hle i (Finset.mem_univ i))
  obtain ⟨z, hz, hzf⟩ := disjoint_fiber_union q U f w hdis hf
  by_contra hn
  have hsize : p+1 ≤ ∑ i, q i := by omega
  let e : (Σ i, Fin (q i)) ≃ Fin (∑ i, q i) := Fintype.equivFinOfCardEq (by simp)
  let j : Fin (p+1) → Fin (∑ i, q i) := Fin.castLE hsize
  have hj : Function.Injective j := by
    intro a b hab
    exact Fin.ext (congrArg (fun i : Fin (∑ i, q i) => i.val) hab)
  let y : Fin (p+1) → ℂ := z ∘ e.symm ∘ j
  apply hv w y
  · intro i
    exact hinside _ _ (hzf (e.symm (j i))).1
  · intro i
    exact (hzf (e.symm (j i))).2
  · exact hz.comp (e.symm.injective.comp hj)

/-- At any interior center the finite analytic order of a fiber is bounded
    by the actual distinct-preimage valence. -/
theorem local_order_le_valence {p q : ℕ} {R : ℝ} {f : ℂ → ℂ} {c v : ℂ}
    (hv : AtMostValentRadius p R f) (hc : ‖c‖ < R)
    (ha : AnalyticAt ℂ (fun z => f z-v) c)
    (ho : analyticOrderAt (fun z => f z-v) c = (q : ENat)) : q ≤ p := by
  by_cases hq : q = 0
  · simp [hq]
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq
    have hU : {z : ℂ | ‖z‖ < R} ∈ 𝓝 c :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hc
    have h := finite_orders_le_valence (ι := Unit) p R f v
      (fun _ => c) (fun _ => q) (fun _ => {z : ℂ | ‖z‖ < R})
      hv (fun _ => hpos) (fun _ => ha) (fun _ => ho) (fun _ => hU)
      (fun _ _ hz => hz) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    simpa using h

end Goodman
end
end
