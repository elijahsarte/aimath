import LongCount
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i : V} {p : ℕ} {C : Config V}

theorem slack_budget (big : p < ceilingMass C)
    (Z : Finset V) (zeros : ∀ z ∈ Z, C z = 0) :
    2*p+2+Z.card ≤ (∑ z,C z)+Fintype.card V := by
  have point (z : V) : 2*((C z+1)/2) + (if z ∈ Z then 1 else 0) ≤ C z+1 := by
    by_cases h : z ∈ Z
    · simp [h,zeros z h]
    simp [h]; omega
  have sum := sum_le_sum (s := univ) fun z _ => point z
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at sum
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,sum_const,card_univ,smul_eq_mul,
    Nat.mul_one,Nat.cast_id] at sum
  unfold ceilingMass at big
  omega

theorem LongFailure.root (h : LongFailure G r p C) : C r = 0 :=
  (radius_small (order_le_rooted_sufficient r h.base) h.base h.big h.fail).1

theorem LongFailure.floor (h : LongFailure G r p C) :
    2*p+3 ≤ (∑ z,C z)+Fintype.card V := by
  have b := slack_budget h.big {r} (by simpa using h.root)
  rw [card_singleton] at b
  omega

theorem LongFailure.tight (h : LongFailure G r p C) (ways : TwoLong G r)
    (size : p+4 ≤ ∑ z,C z) (hi : 2 ≤ C i)
    (S : Finset V) (reach : ∀ a ∈ S, LongWay G r i a) :
    p+S.card ≤ Fintype.card V+3 := by
  have vacant (a) (ha : a ∈ S) := h.vacant size hi (reach a ha)
  have out : r ∉ S := fun hr => (vacant r hr).2.ne rfl
  have b := slack_budget h.big (insert r S) (by
    intro z hz
    rcases mem_insert.mp hz with e|e
    · subst z; exact h.root
    exact (vacant z e).1)
  rw [card_insert_of_notMem out] at b
  have := h.short ways
  omega

theorem two_long_odd (ways : TwoLong G r)
    (slack : Fintype.card V+2 ≤ p)
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (Q : Config V) (big : p < ceilingMass Q) : Produces G Q (pile r 2) := by
  by_contra fail
  obtain ⟨B,mass,no,live⟩ := odd_minimal Q big fail
  have h : LongFailure G r p B := ⟨base,mass,no,live⟩
  have := h.floor
  obtain ⟨i,_,hi,_⟩ := pair_units (C := B) (by omega)
  obtain ⟨a,b,d,x,y⟩ := ways i (h.deep hi)
  have cap := h.tight ways (by omega) hi {a,b} (by simp [x,y])
  simp [d] at cap
  omega

end Pebbling
#print axioms Pebbling.two_long_odd
