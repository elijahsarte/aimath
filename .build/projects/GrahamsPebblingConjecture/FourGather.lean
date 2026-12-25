import DeepBoundary
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i x a b : V} {C : Config V}

theorem LongFailure.common (h : LongFailure G r (Fintype.card V) C)
    (size : Fintype.card V+6 ≤ ∑ z,C z)
    (hi : 2 ≤ C i) (e : G.Adj i x) (w : LastTwo G r x a)
    (j) (hj : 2 ≤ C j) (way : LongWay G r j a) : G.Adj j x := by
  by_cases same : i = j
  · exact same ▸ e
  obtain ⟨y,v,z⟩ := way
  by_cases eq : x = y
  · exact eq.symm ▸ v
  exfalso
  apply fork_payment h.base h.fail size _ (h.deep hi) (h.deep hj) eq
    (h.live i hi x e) (h.live j hj y v) e v w.1 z.1 w.2.1
  intro k
  by_cases id : k = i
  · subst k; simp [pile,same,hi]
  by_cases jd : k = j
  · subst k; simp [pile,Ne.symm same,hj]
  simp [pile,id,jd]

theorem LongFailure.four_gather (h : LongFailure G r (Fintype.card V) C)
    (ways : TwoLong G r) (five : pairMass C = 5) :
    ∃ x a, LastTwo G r x a ∧ ∃ U : Config V, (∑ z,U z) = 4 ∧
      (∀ z, U z ≤ C z/2) ∧ (∀ z, 0 < U z → G.Adj z x) := by
  classical
  have size := RootTree.mass_decompose C
  have big := h.big
  have small := h.short ways
  let Z := (univ.filter (fun z => C z = 0)).erase r
  have zeros := empty_budget (le_refl _) h.big (univ.filter (fun z => C z = 0))
    (fun z hz => (mem_filter.mp hz).2)
  have card : Z.card+1 = (univ.filter (fun z => C z = 0)).card :=
    card_erase_add_one (mem_filter.mpr ⟨mem_univ r,h.root⟩)
  let R (i a : V) := 2 ≤ C i ∧ LongWay G r i a
  let W (i a : V) := if R i a then C i/2 else 0
  have lower (i : V) : 2*(C i/2) ≤ ∑ a ∈ Z,W i a := by
    by_cases hi : 2 ≤ C i
    · obtain ⟨a,b,d,u,v⟩ := ways i (h.deep hi)
      have sub : ({a,b} : Finset V) ⊆ Z := by
        have za := (h.vacant (by omega) hi u)
        have zb := (h.vacant (by omega) hi v)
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
  have ex : ∃ a ∈ Z, 4 ≤ ∑ i,W i a := by
    by_contra! tiny
    have le := total.trans (sum_le_sum (s := Z) (g := fun _ => 3) fun a ha =>
      Nat.le_of_lt_succ (tiny a ha))
    rw [sum_const,smul_eq_mul] at le
    unfold pairMass at five
    omega
  obtain ⟨a,_,many⟩ := ex
  obtain ⟨U,sub,count⟩ := subconfig_of_size (fun i => W i a) 4 many
  have path (z) (hz : 0 < U z) : R z a := by
    by_contra neg
    have le : U z ≤ W z a := sub z
    simp [W,neg] at le
    omega
  have non : ∃ i, 0 < U i := by
    by_contra! none
    have zero := sum_eq_zero (s := univ) (f := U) fun i _ => Nat.eq_zero_of_le_zero (none i)
    omega
  obtain ⟨i,hi⟩ := non
  obtain ⟨ci,x,e,w⟩ := path i hi
  refine ⟨x,a,w,U,count,?_,?_⟩
  · intro z
    have le : U z ≤ W z a := sub z
    unfold W at le
    split at le <;> omega
  intro z hz
  exact h.common (by omega) ci e w z (path z hz).1 (path z hz).2

end Pebbling
#print axioms Pebbling.LongFailure.common
#print axioms Pebbling.LongFailure.four_gather
