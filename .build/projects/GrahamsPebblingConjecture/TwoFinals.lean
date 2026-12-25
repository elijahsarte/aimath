import FinalCap
import ReachableDonor
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r : V} {p : ℕ} {C : Config V}

theorem LongFailure.avoid (h : LongFailure G r p C) (ways : TwoLong G r) (f : V) :
    ∃ a, a ≠ f ∧ G.Adj a r ∧ Produces G C (pile a 2) := by
  classical
  by_contra! fail
  let Z := (univ.filter (fun z => C z = 0)).erase r
  have order := order_le_rooted_sufficient r h.base
  have zeros := empty_budget order h.big (univ.filter (fun z => C z = 0))
    (fun z hz => (mem_filter.mp hz).2)
  have card : Z.card+1 = (univ.filter (fun z => C z = 0)).card :=
    card_erase_add_one (mem_filter.mpr ⟨mem_univ r,h.root⟩)
  have vacant (i a : V) (hi : 2 ≤ C i) (w : LongWay G r i a) (ne : a ≠ f) : a ∈ Z := by
    obtain ⟨x,u,v⟩ := w
    have zero := final_gateway_zero (fail a ne v.2.1) hi (h.deep hi) (h.live i hi x u) u v
    exact mem_erase.mpr ⟨v.2.1.ne,mem_filter.mpr ⟨mem_univ _,zero⟩⟩
  have size : p+4 ≤ ∑ z,C z := by
    have := h.floor
    obtain ⟨i,_,hi,_⟩ := pair_units (C := C) (by omega)
    obtain ⟨a,b,d,u,v⟩ := ways i (h.deep hi)
    have non : Z.Nonempty := by
      by_cases eq : a = f
      · exact ⟨b,vacant i b hi v (eq ▸ d.symm)⟩
      exact ⟨a,vacant i a hi u eq⟩
    have := card_pos.mpr non
    omega
  have count := RootTree.mass_decompose C
  have small := h.short ways
  have big := h.big
  have lim : ceilingMass C ≤ p+1 := by
    by_contra! large
    exact h.fail (long_slack ways (by omega : Fintype.card V < p+1)
      (fun D m => h.base D (by omega)) C large)
  unfold pairMass at count
  let R (i a : V) := 2 ≤ C i ∧ LongWay G r i a
  let W (i a : V) := if R i a then C i/2 else 0
  have upper (a : V) : (∑ i,W i a) ≤ 2 + if a = f then 3 else 0 := by
    by_cases e : a = f
    · simp only [e, ↓reduceIte]
      exact le_trans (sum_le_sum (g := fun i => C i/2) fun i _ => by unfold W; split <;> omega)
        (by omega)
    simp only [e, ↓reduceIte,add_zero]
    by_cases ar : G.Adj a r
    · simpa [W,← sum_filter] using final_cap h (fail a e ar) (univ.filter (fun i => R i a))
        (fun i hi => (mem_filter.mp hi).2)
    have no (i : V) : ¬ R i a := by
      rintro ⟨_,_,_,w⟩
      exact ar w.2.1
    simp [W,no]
  have lower (i : V) : 2*(C i/2) ≤ ∑ a ∈ Z,W i a := by
    by_cases hi : 2 ≤ C i
    · obtain ⟨a,b,d,u,v⟩ := ways i (h.deep hi)
      have sub : ({a,b} : Finset V) ⊆ Z := by
        have za := (h.vacant size hi u)
        have zb := (h.vacant size hi v)
        intro z hz
        rcases mem_insert.mp hz with e|e
        · subst z; exact mem_erase.mpr ⟨za.2.ne,mem_filter.mpr ⟨mem_univ _,za.1⟩⟩
        have eq := mem_singleton.mp e
        subst z; exact mem_erase.mpr ⟨zb.2.ne,mem_filter.mpr ⟨mem_univ _,zb.1⟩⟩
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (f := W i) (fun _ _ _ => Nat.zero_le _))
      simp [W,R,hi,u,v,d,two_mul]
    have : C i/2 = 0 := by omega
    simp [this]
  have total := (sum_le_sum (s := univ) fun i _ => lower i)
  rw [← mul_sum,sum_comm] at total
  have le := total.trans (sum_le_sum (s := Z) fun a _ => upper a)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq'] at le
  split at le <;> omega

theorem donor_avoid (ways : TwoLong G r)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (big : p < ceilingMass C) (no : ¬ Produces G C (pile r 2)) (f : V) :
    ∃ a, a ≠ f ∧ G.Adj a r ∧ Produces G C (pile a 2) := by
  obtain ⟨D,move,mass,fail,live⟩ := reachable_donor C big no
  have h : LongFailure G r p D := ⟨base,mass,fail,live⟩
  obtain ⟨a,ne,edge,win⟩ := h.avoid ways f
  exact ⟨a,ne,edge,move.trans win⟩
end Pebbling
#print axioms Pebbling.LongFailure.avoid
#print axioms Pebbling.donor_avoid
