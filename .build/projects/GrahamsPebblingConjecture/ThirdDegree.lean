import VirtualThird

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal d : ℕ}
    [DecidableRel H.Adj]

theorem third_degree (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (high : 4*Fintype.card I+d+5 < 4*p)
    (C : Config (V × I)) (size : 4*p+4*Fintype.card I ≤ (∑ z,C z)+d+5) :
    Solvable (G □ H) C (r,t) := by
  have localBound (i : I) (_ : i ∈ univ) := (score_bound (amount C i)).1
  have raw := sum_le_sum (s := univ) localBound
  have b := raw
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,amount_total,sum_const,card_univ,smul_eq_mul] at b
  rw [Nat.mul_comm (Fintype.card I)] at b
  change (∑ z,C z) + holes (amount C) ≤ 4*score (amount C)+_ at b
  have big : Fintype.card I < score (amount C) := by omega
  by_cases room : holes (amount C)+2*(p-score (amount C)) ≤ d+1 ∨ p-score (amount C) = 0
  · obtain ⟨D,move,eq⟩ := fill f degree _ C big room
    exact move.trans (redeem f D (base _ (by change p ≤ score (amount D); omega)))
  have slack : (∑ i,(4*quota (amount C i)+4)) ≤
      (∑ i,(amount C i + miss (amount C i))) + 1 := by
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,amount_total,sum_const,card_univ,smul_eq_mul]
    change 4*score (amount C)+_ ≤ (∑ z,C z)+holes (amount C)+1
    omega
  obtain ⟨i,tall⟩ := donor_exists _ big
  apply simulate_third f C tall
  · intro j edge
    have ji : j ∈ univ.erase i := mem_erase.mpr ⟨edge.ne.symm,mem_univ _⟩
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ ji,← add_sum_erase _ _ ji] at slack
    have rest := sum_le_sum (s := (univ.erase i).erase j)
      (fun z _ => (score_bound (amount C z)).1)
    have := score_bound (amount C i)
    have := score_bound (amount C j)
    omega
  apply base
  simp only [Pi.add_apply,sum_add_distrib]
  have one : (∑ z,pile i 1 z) = 1 := by simp [pile]
  rw [one]
  change p ≤ score (amount C)+1
  omega

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.third_degree
