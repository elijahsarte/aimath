import BlockedRows

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V}

theorem single_cost (f : Row.Frame G r) (C : Config (V × I)) {i j : I}
    (edge : H.Adj i j) (tall : 2 ≤ quota (amount C i))
    (full : miss (amount C i) = 0) (other : miss (amount C j) = 0) :
    ∃ D, Produces (G □ H) C D ∧ score (amount D) = score (amount C)+1 ∧
      holes (amount D) ≤ holes (amount C)+4 := by
  unfold quota at tall
  obtain ⟨D,one,h⟩ := send f C edge (by omega)
  have point (z) : quota (amount D z) = quota (amount C z) + pile j 1 z := by
    have hz := h z
    by_cases zi : z = i
    · subst z
      simp [pile,edge.ne] at hz ⊢
      unfold miss at full
      unfold quota at full ⊢
      split at full <;> omega
    by_cases zj : z = j
    · subst z
      simp [pile,zi] at hz ⊢
      unfold miss at other
      unfold quota at other ⊢
      split at other <;> omega
    simp [pile,zi,zj] at hz ⊢
    rw [hz]
  refine ⟨D,one,by simp [score,point,sum_add_distrib,pile],?_⟩
  have cost (z) : miss (amount D z) ≤ miss (amount C z) + pile i 1 z + pile j 1 z := by
    have hz := h z
    have le := (score_bound (amount D z)).2
    by_cases a : z = i
    · subst z; simp [pile]; omega
    by_cases b : z = j
    · subst z; simp [pile]; omega
    simp [pile,a,b] at hz ⊢
    rw [hz]
  have e := sum_le_sum (s := univ) fun z _ => cost z
  simp [sum_add_distrib,pile] at e
  unfold holes
  omega

open BlockedRows
variable {t : I} {p goal T : ℕ}

theorem blocked_bound (f : Row.Frame G r) (cap : I → ℕ)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Produces H D (pile t goal))
    (localCap : ∀ i, Produces H (pile i (cap i+1)) (pile t goal))
    (test : ∀ B : Finset I, 4*min (p-1) (∑ i, budget H B cap 1 i) + 4*Fintype.card I <
      T+B.card)
    (C : Config (V × I)) (size : T ≤ ∑ z, C z) :
    Produces (G □ H) C (pile (r,t) goal) := by
  let q := fun (D : Config (V × I)) i => quota (amount D i)
  let m := fun (D : Config (V × I)) i => miss (amount D i)
  apply certificate q m cap 1 4 T C _ _ _ _ test
  · have b := sum_le_sum (s := univ) fun i _ => (score_bound (amount C i)).1
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,amount_total,sum_const,card_univ,smul_eq_mul] at b
    rw [Nat.mul_comm (Fintype.card I)] at b
    unfold m q
    omega
  · intro D fail
    have stuck : ¬ Produces H (q D) (pile t goal) := by
      intro go
      apply fail
      apply independent_fiber_packet_delivery D (q D) goal _ go
      intro i
      by_cases h : quota (amount D i) = 0
      · apply Produces.of_le
        intro z
        simp [pile,q,h]
      apply Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
      change 4*quota (amount D i) < amount D i
      unfold quota at h ⊢
      omega
    refine ⟨lt_of_not_ge (fun h => stuck (base _ h)),?_⟩
    intro i
    by_contra! huge
    apply stuck
    refine (Produces.of_le ?_).trans (localCap i)
    intro z
    by_cases e : z = i <;> simp [pile,e,huge]
  intro D i tall free
  obtain ⟨j,a,hj,one|⟨k,b,hk,ne⟩⟩ := escape free
  · exact single_cost f D a tall one hj
  obtain ⟨E,go,up,cost⟩ := double_upgrade f D a b ne tall hj hk
  exact ⟨E,go,up,cost.trans (Nat.add_le_add_left (by decide : 2 ≤ 4) _)⟩

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.blocked_bound
