import CrossPool
namespace Pebbling
open Finset SimpleGraph
variable {I : Type} [DecidableEq I] {H : SimpleGraph I} {t w : I} {c : Config I}

theorem cross_cover_fee (S : Finset I) (adj : ∀ i ∈ S, H.Adj i w)
    {L n : ℕ} (large : 12 ≤ n)
    (pay : Solvable H (pile w (L+1)) t) (fail : ¬Solvable H c t) :
    (∑ i ∈ insert w S, (4*c i+8-n)) ≤ 8*L+12-n := by
  let T := (insert w S).filter (fun i => n ≤ 4*c i+8)
  have cut : (∑ i ∈ insert w S,(4*c i+8-n)) = ∑ i ∈ T,(4*c i+8-n) := by
    symm
    apply sum_subset (filter_subset ..)
    intro i hi out
    simp [hi] at out
    omega
  rw [cut]
  by_cases empty : T = ∅
  · simp [empty]
  have pos := card_pos.mpr (ne_empty_iff_nonempty.mp empty)
  have bound := cross_pool_limit (T.erase w) (w := w) (by
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    exact adj i ((mem_insert.mp (mem_filter.mp mem).1).resolve_left ne)) pay fail
  have mass : (∑ i ∈ T,c i) ≤ 2*L+T.card := by
    by_cases hw : w ∈ T
    · have eq := add_sum_erase T c hw
      rw [card_erase_of_mem hw] at bound
      omega
    rw [erase_eq_of_notMem hw] at bound
    omega
  have eq := sum_congr (s₁ := T) rfl (fun i hi =>
    show 4*c i+8-n+n = 4*c i+8 from Nat.sub_add_cancel (mem_filter.mp hi).2)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at eq
  have gain := Nat.mul_le_mul_left (n-12) pos
  rw [Nat.mul_one,Nat.sub_mul,Nat.mul_comm n] at gain
  have high := Nat.mul_le_mul_left T.card large
  omega
end Pebbling
#print axioms Pebbling.cross_cover_fee
