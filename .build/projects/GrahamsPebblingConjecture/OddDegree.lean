import OddImprove

namespace Pebbling.OddStock
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal d : ℕ}
    [DecidableRel H.Adj]

theorem fill (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (k : ℕ) (C : Config (V × I)) (big : 2*Fintype.card I < score (amount C))
    (room : holes (amount C)+2*k ≤ d+2 ∨ k = 0) :
    ∃ D, Produces (G □ H) C D ∧ score (amount D) = score (amount C)+k := by
  induction k generalizing C with
  | zero => exact ⟨C,Produces.of_le le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨i,tall⟩ := donor_exists _ big
    have active := (stock_bound _).2.2 tall
    have count := receivers H (amount C) i d (degree i)
    let S := univ.filter (fun j => H.Adj i j ∧ miss (amount C j) = 0)
    change _ ≤ holes (amount C) + S.card at count
    by_cases two : 1 < S.card
    · obtain ⟨j,hj,l,hl,ne⟩ := one_lt_card.mp two
      obtain ⟨a,x⟩ := (mem_filter.mp hj).2
      obtain ⟨b,y⟩ := (mem_filter.mp hl).2
      obtain ⟨D,move,up,loss⟩ := double_upgrade f C a b ne tall x y
      obtain ⟨E,go,hit⟩ := ih D (by omega) (by omega)
      exact ⟨E,move.trans go,by omega⟩
    have pos : 0 < S.card := by omega
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨edge,y⟩ := (mem_filter.mp hj).2
    have full : miss (amount C i) = 1 := by omega
    obtain ⟨D,go,up⟩ := single_upgrade f C edge tall full y
    exact ⟨D,go,by omega⟩

theorem degree_bound (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Produces H D (pile t goal))
    (high : 8*Fintype.card I+d+2 ≤ 2*p)
    (C : Config (V × I)) (size : 2*p+4*Fintype.card I ≤ ceilingMass C+d+2) :
    Produces (G □ H) C (pile (r,t) goal) := by
  have b := sum_congr (s₁ := univ) rfl fun i _ => (stock_bound (amount C i)).1
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at b
  rw [Nat.mul_comm (Fintype.card I)] at b
  change (∑ i,amount C i) + holes (amount C) = 2*score (amount C)+_ at b
  have le : ceilingMass C ≤ ∑ i, amount C i := by
    unfold ceilingMass
    rw [Fintype.sum_prod_type,sum_comm]
    exact sum_le_sum fun i _ => (bounds (fun x => C (x,i))).1
  have big : 2*Fintype.card I < score (amount C) := by
    by_contra! h
    have empty : holes (amount C) = 0 := by omega
    have z : ∀ i, quota (amount C i) = 0 := by
      intro i
      have l : miss (amount C i) ≤ holes (amount C) :=
        single_le_sum (f := fun j => miss (amount C j)) (fun j _ => Nat.zero_le _) (mem_univ i)
      rw [(stock_bound _).2.1.mp (by omega : miss (amount C i) = 0)]
      rfl
    have zero : score (amount C) = 0 := by simp [score,z]
    have pos := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨t⟩)
    omega
  obtain ⟨D,move,eq⟩ := fill f degree (p-score (amount C)) C (by omega) (by omega)
  refine move.trans (independent_fiber_packet_delivery D (fun i => quota (amount D i)) goal ?_
    (base _ (by change p ≤ score (amount D); omega)))
  exact fun i => pay f (fun x => D (x,i))

theorem degree_graham (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (ratio : 4*Fintype.card I ≤ p+d+3)
    :
    (∀ C : Config (V × I), 5*p ≤ ∑ z, C z → Solvable (G □ H) C (r,t)) ∧
    (∀ C : Config (V × I), 5*p < ceilingMass C → Produces (G □ H) C (pile (r,t) 2)) := by
  by_cases high : 4*Fintype.card I ≤ p+3
  · exact pentagon_large_partner f base high
  have count : d+1 ≤ Fintype.card I := by
    have sub : insert t (univ.filter (H.Adj t)) ⊆ univ := subset_univ _
    have le := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_univ] at le
    have := degree t
    omega
  by_cases small : d ≤ 1
  · apply pentagon_partner_step f _ base (by omega)
    intro i
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.filter (H.Adj i)).card by
      have := degree i
      omega)
    exact ⟨j,(mem_filter.mp hj).2⟩
  refine ⟨Pentagon.degree_graham f degree base ratio,?_⟩
  intro C size
  apply degree_bound f degree (double_at_twice base) _ C (by omega)
  omega

end Pebbling.OddStock
#print axioms Pebbling.OddStock.degree_graham
