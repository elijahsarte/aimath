import BlockedRows

namespace Pebbling.OddStock
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V}

open BlockedRows
variable {t : I} {p goal T : ℕ}

theorem blocked_bound (f : Row.Frame G r) (cap : I → ℕ)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Produces H D (pile t goal))
    (localCap : ∀ i, Produces H (pile i (cap i+1)) (pile t goal))
    (test : ∀ B : Finset I, 2*min (p-1) (∑ i, budget H B cap 2 i) + 4*Fintype.card I <
      T+B.card)
    (C : Config (V × I)) (size : T ≤ ceilingMass C) :
    Produces (G □ H) C (pile (r,t) goal) := by
  let q := fun (D : Config (V × I)) i => quota (amount D i)
  let m := fun (D : Config (V × I)) i => miss (amount D i)
  apply certificate q m cap 2 2 T C _ _ _ _ test
  · have b := sum_congr (s₁ := univ) rfl fun i _ => (stock_bound (amount C i)).1
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at b
    rw [Nat.mul_comm (Fintype.card I)] at b
    change (∑ i,amount C i) + holes (amount C) = 2*score (amount C)+_ at b
    have le : ceilingMass C ≤ ∑ i, amount C i := by
      unfold ceilingMass
      rw [Fintype.sum_prod_type,sum_comm]
      exact sum_le_sum fun i _ => (bounds (fun x => C (x,i))).1
    change T + holes (amount C) ≤ 2*score (amount C)+_
    omega
  · intro D fail
    have stuck : ¬ Produces H (q D) (pile t goal) := by
      intro go
      apply fail
      apply independent_fiber_packet_delivery D (q D) goal _ go
      exact fun i => pay f (fun x => D (x,i))
    refine ⟨lt_of_not_ge (fun h => stuck (base _ h)),?_⟩
    intro i
    by_contra! huge
    apply stuck
    refine (Produces.of_le ?_).trans (localCap i)
    intro z
    by_cases e : z = i <;> simp [pile,e,huge]
  intro D i tall free
  obtain ⟨j,a,hj,one|⟨k,b,hk,ne⟩⟩ := escape free
  · have h := (stock_bound (amount D i)).2.2 tall
    change miss (amount D i) = 0 at one
    omega
  exact double_upgrade f D a b ne tall hj hk

end Pebbling.OddStock
#print axioms Pebbling.OddStock.blocked_bound
