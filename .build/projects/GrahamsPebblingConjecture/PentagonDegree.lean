import PentagonImprove

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal d : ℕ}
    [DecidableRel H.Adj]

theorem fill (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (k : ℕ) (C : Config (V × I)) (big : Fintype.card I < score (amount C))
    (room : holes (amount C)+2*k ≤ d+1 ∨ k = 0) :
    ∃ D, Produces (G □ H) C D ∧ score (amount D) = score (amount C)+k := by
  induction k generalizing C with
  | zero => exact ⟨C,Produces.of_le le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨i,tall⟩ := donor_exists _ big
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
    have full : miss (amount C i) = 0 := by omega
    obtain ⟨D,go,up⟩ := single_upgrade f C edge tall full y
    exact ⟨D,go,by omega⟩

theorem degree_bound (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Produces H D (pile t goal))
    (high : 4*Fintype.card I+d+3 < 4*p)
    (C : Config (V × I)) (size : 4*p+4*Fintype.card I ≤ (∑ z,C z)+d+3) :
    Produces (G □ H) C (pile (r,t) goal) := by
  have b := sum_le_sum (s := univ) fun i _ => (score_bound (amount C i)).1
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,amount_total,sum_const,card_univ,smul_eq_mul] at b
  rw [Nat.mul_comm (Fintype.card I)] at b
  change (∑ z,C z) + holes (amount C) ≤ 4*score (amount C)+_ at b
  obtain ⟨D,move,eq⟩ := fill f degree (p-score (amount C)) C (by omega) (by omega)
  refine move.trans (independent_fiber_packet_delivery D (fun i => quota (amount D i)) goal ?_
    (base _ (by change p ≤ score (amount D); omega)))
  intro i
  by_cases h : quota (amount D i) = 0
  · apply Produces.of_le
    intro z
    simp [pile,h]
  apply Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  change 4*quota (amount D i) < amount D i
  unfold quota at h ⊢
  omega

theorem degree_graham (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (ratio : 4*Fintype.card I ≤ p+d+3)
    (C : Config (V × I)) (size : 5*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  by_cases high : 4*Fintype.card I ≤ p+3
  · exact (pentagon_large_partner f base high).1 C size
  have count : d+1 ≤ Fintype.card I := by
    have sub : insert t (univ.filter (H.Adj t)) ⊆ univ := subset_univ _
    have le := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_univ] at le
    have := degree t
    omega
  apply degree_bound f degree base _ C (by omega)
  omega

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.degree_graham
