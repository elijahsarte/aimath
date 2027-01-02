import LongCap
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i a : V} {p : ℕ} {C : Config V}

def TwoLong (G : SimpleGraph V) (r : V) :=
  ∀ i, Deep G r i → ∃ a b, a ≠ b ∧ LongWay G r i a ∧ LongWay G r i b

theorem LongFailure.vacant (h : LongFailure G r p C)
    (size : p+4 ≤ ∑ z,C z) (hi : 2 ≤ C i) (path : LongWay G r i a) :
    C a = 0 ∧ G.Adj a r := by
  obtain ⟨x,u,w⟩ := path
  exact ⟨gateway_zero h.base h.fail size hi (h.deep hi) (h.live i hi x u) u w,w.2.1⟩

theorem LongFailure.short (h : LongFailure G r p C) (ways : TwoLong G r) :
    (∑ z,C z) < p+7 := by
  classical
  by_contra! size
  let Z := univ.filter (fun z => C z = 0)
  let R (i a : V) := 2 ≤ C i ∧ LongWay G r i a
  let W (i a : V) := if R i a then C i/2 else 0
  have upper (a : V) : (∑ i,W i a) ≤ 2 := by
    simpa [W,← sum_filter] using h.cap (a := a) size (univ.filter (fun i => R i a))
      (fun i hi => (mem_filter.mp hi).2)
  have lower (i : V) : 2*(C i/2) ≤ ∑ a ∈ Z,W i a := by
    by_cases hi : 2 ≤ C i
    · obtain ⟨a,b,d,u,v⟩ := ways i (h.deep hi)
      have sub : ({a,b} : Finset V) ⊆ Z := by
        have za := (h.vacant (by omega) hi u).1
        have zb := (h.vacant (by omega) hi v).1
        intro z hz
        rcases mem_insert.mp hz with e|e
        · subst z; exact mem_filter.mpr ⟨mem_univ _,za⟩
        have eq := mem_singleton.mp e
        subst z; exact mem_filter.mpr ⟨mem_univ _,zb⟩
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (f := W i) (fun _ _ _ => Nat.zero_le _))
      simp [W,R,hi,u,v,d,two_mul]
    have : C i/2 = 0 := by omega
    simp [this]
  have total := (sum_le_sum (s := univ) fun i _ => lower i)
  rw [← mul_sum,sum_comm] at total
  have le := total.trans (sum_le_sum (s := Z) fun a _ => upper a)
  rw [sum_const,smul_eq_mul] at le
  have order := order_le_rooted_sufficient r h.base
  have tight := empty_budget order h.big Z (fun z hz => (mem_filter.mp hz).2)
  have one (z : V) : C z + (if z ∈ Z then 1 else 0) ≤ 2*(C z/2)+1 := by
    simp [Z]; split <;> omega
  have b := sum_le_sum (s := univ) fun z _ => one z
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at b
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,sum_const,card_univ,smul_eq_mul,
    Nat.mul_one,Nat.cast_id] at b
  omega

end Pebbling
#print axioms Pebbling.LongFailure.short
