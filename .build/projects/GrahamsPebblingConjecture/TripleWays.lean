import GatewayIncidence
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}

noncomputable def gateways (H : SimpleGraph I) (t i : I) : Finset I := by
  classical exact univ.filter fun u => H.Adj i u ∧ H.Adj u t

omit [DecidableEq I] in
@[simp] theorem mem_gateways (u : I) {i : I} :
    u ∈ gateways H t i ↔ H.Adj i u ∧ H.Adj u t := by
  classical simp [gateways]

def TripleWays (H : SimpleGraph I) (t : I) :=
  ∀ i, i ≠ t → ¬ H.Adj i t → 3 ≤ (gateways H t i).card

theorem TripleWays.escape (ways : TripleWays H t) {i : I} (it : i ≠ t) (far : ¬ H.Adj i t)
    (Y : Finset I) (small : Y.card ≤ 2) :
    ∃ u ∈ gateways H t i, u ∉ Y := by
  by_contra! no
  have sub : gateways H t i ⊆ Y := fun u hu => no u hu
  have := card_le_card sub
  have := ways i it far
  omega

theorem TripleWays.remainder (ways : TripleWays H t)
    (Y : Finset I) (small : Y.card ≤ 2) {A : Finset I}
    (removed : ∀ u ∈ A, H.Adj u t → u ∈ Y) :
    BranchVia H t (univ.erase t \ A) := by
  intro i hi far
  obtain ⟨u,hu,off⟩ := ways.escape (mem_erase.mp (mem_sdiff.mp hi).1).1 far Y small
  obtain ⟨iu,ut⟩ := (mem_gateways u).mp hu
  exact ⟨u,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ut.ne,mem_univ _⟩,
    fun h => off (removed u h ut)⟩,iu,ut⟩

theorem TripleWays.odd (ways : TripleWays H t)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2)) :
    OddBranch G r p H t (univ.erase t) := by
  classical
  intro C high
  by_contra bad
  let X := univ.erase t
  have near (u : I) (ut : H.Adj u t) : layerCost C u ≤ p := by
    by_contra! expensive
    have pay := branch_one base two (H := H) (t := t) (X := {u})
      (by intro i hi no; exact (no ((mem_singleton.mp hi).symm ▸ ut)).elim) C (by simpa)
    exact bad (branch_split base two (singleton_subset_iff.mpr (mem_erase.mpr ⟨ut.ne,mem_univ _⟩))
      ((SquareFan.edge ut).branch base two)
      (ways.remainder {u} (by simp) (fun _ h _ => h)) pay high)
  have far (i : I) (hi : p < layerCost C i) : ¬ H.Adj i t :=
    fun it => (not_le_of_gt hi) (near i it)
  have price (i) (hx : i ∈ X) (hi : p < layerCost C i) (u) (hu : u ∈ gateways H t i) :
      layerCost C i + layerCost C u ≤ 2*p := by
    by_contra! above
    obtain ⟨iu,ut⟩ := (mem_gateways u).mp hu
    have it := (mem_erase.mp hx).1
    obtain ⟨v,hv,off⟩ := ways.escape it (far i hi) {u} (by simp)
    obtain ⟨iv,vt⟩ := (mem_gateways v).mp hv
    have uv : u ≠ v := fun e => off (mem_singleton.mpr e.symm)
    let Y : Finset I := {u,v,i}
    have sub : Y ⊆ X := insert_subset (mem_erase.mpr ⟨ut.ne,mem_univ _⟩) (insert_subset (mem_erase.mpr ⟨vt.ne,mem_univ _⟩) (singleton_subset_iff.mpr hx))
    have via : BranchVia H t (X \ Y) := by
      apply ways.remainder {u,v} card_le_two
      intro j hj jt
      simp [Y] at hj
      rcases hj with e|e|e
      · simp [e]
      · simp [e]
      exact (far i hi (e ▸ jt)).elim
    have pay : Solvable (G □ H) (branchStock C Y) (r,t) := by
      by_contra fail
      have bound := gateway_charge base two _ fail iu ut
      have eq (j) (hj : j ∈ Y) : layerCost (branchStock C Y) j = layerCost C j := by
        simp [layerCost,branchStock,hj]
      rw [eq i (by simp [Y]),eq u (by simp [Y])] at bound
      omega
    exact bad (branch_split base two sub
      (square_branch base two uv it ut.symm vt.symm iu.symm iv.symm) via pay high)
  have bound : (∑ i ∈ X,layerCost C i) ≤ X.card*p := by
    apply incidence_cost X _ (gateways H t) (fun i hx hi => ways i (mem_erase.mp hx).1 (far i hi))
      _ price
    · intro u _
      by_cases ut : H.Adj u t
      · exact gateway_three two bad _ ut (fun i hi => (mem_filter.mp hi).2.1)
          (fun i hi => ((mem_gateways u).mp (mem_filter.mp hi).2.2).1)
      simp [ut]
    intro i _ _ u hu
    exact mem_erase.mpr ⟨((mem_gateways u).mp hu).2.ne,mem_univ _⟩
  have rich : p < layerCost C t := by
    rw [add_mul,one_mul] at high
    unfold X at bound
    omega
  exact bad (((SquareFan.empty (H := H) (t := t)).branch base two) C (by simpa))

end Pebbling
#print axioms Pebbling.TripleWays.odd
