import VirtualStock

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal d : ℕ}
    [DecidableRel H.Adj]

theorem virtual_degree (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (high : 4*Fintype.card I+d+4 < 4*p)
    (C : Config (V × I)) (size : 4*p+4*Fintype.card I ≤ (∑ z,C z)+d+4) :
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
  have tight : (∑ z,C z)+holes (amount C) = 4*score (amount C)+Fintype.card I*4 := by omega
  have exactSum : (∑ i,(amount C i + miss (amount C i))) = ∑ i,(4*quota (amount C i)+4) := by
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,amount_total,sum_const,card_univ,smul_eq_mul]
    exact tight
  have residue (j : I) : 4*quota (amount C j)+3 ≤ amount C j := by
    have e := (sum_eq_sum_iff_of_le localBound).mp exactSum j (mem_univ _)
    have := (score_bound (amount C j)).2
    omega
  obtain ⟨i,tall⟩ := donor_exists _ big
  apply simulate f C tall residue
  apply base
  simp only [Pi.add_apply,sum_add_distrib]
  have one : (∑ z,pile i 1 z) = 1 := by simp [pile]
  rw [one]
  change p ≤ score (amount C)+1
  omega

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.virtual_degree
