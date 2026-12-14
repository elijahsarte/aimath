import SpiderReserve
import TreeQuota

namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {r : V}

/-- The reserve lemma for half-size pair supply, at arbitrary order. -/
theorem half_reserve {p : ℕ} {S : Finset V}
    (few : S.card + p/2 ≤ p)
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (profile : ∀ D : Config V, p < ceilingMass D → ¬ across G r D 1 →
      ceilingMass D = p+1 ∧ p/2 ≤ pairMass D ∧ ∀ x, 2 ≤ D x → x ∈ S)
    (k : ℕ) (C : Config V) (large : (k+1)*p < ceilingMass C)
    (fail : ¬ across G r C (k+1)) :
    2*((k+1)*p) ≤ (∑ x, C x) + p/2 ∧ p/2 ≤ ∑ x, C x / 2 / (k+1) := by
  obtain ⟨cost,lower,loc⟩ := across_exception base profile k C large fail
  constructor
  · have eq : ceilingMass C + pairMass C = ∑ x, C x := by
      unfold ceilingMass pairMass
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by omega
    rw [Nat.succ_mul] at cost ⊢
    omega
  · by_contra! small
    have le := column_rounding C S loc (k+1) (by omega)
    have h := Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos k)
    have g := Nat.mul_le_mul_right k few
    rw [Nat.add_mul,Nat.mul_comm (p/2),Nat.mul_comm p] at g
    rw [Nat.succ_mul k (p/2)] at h
    simp only [Nat.succ_eq_add_one] at h
    simp only [Nat.add_sub_cancel] at le
    omega

theorem half_spare {p q B : ℕ} (pos : 1 ≤ q) (supply : (2*q+1)*p ≤ B) :
    2*q*p+2*(p/2) ≤ B ∧ 2*(p/2)+p ≤ B := by
  rw [Nat.add_mul,one_mul] at supply
  have h := Nat.le_mul_of_pos_left p (show 0 < 2*q by omega)
  omega

theorem finite_demand_cutoff {p c : ℕ} {S : Finset V}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (profile : ∀ D : Config V, p < ceilingMass D → ¬ across G r D 1 →
      ceilingMass D = p+1 ∧ p/2 ≤ pairMass D ∧ ∀ x, 2 ≤ D x → x ∈ S)
    (cheap : ∀ x ∈ S, Solvable G (pile x c) r) (discount : c < p)
    (k : ℕ) (many : S.card ≤ k+1)
    (C : Config V) (large : (k+1+1)*p < ceilingMass C) :
    across G r C (k+1+1) := by
  apply across_large base profile cheap discount k _ C large
  have a := Nat.mul_le_mul_right (c-1) many
  have b := Nat.mul_lt_mul_of_pos_left (show c-1 < p by omega) (Nat.succ_pos k)
  simp only [Nat.succ_eq_add_one] at b
  omega

/-- Remove the near-source mark budget from one short segment. -/
theorem interval_blocks (p m h z : ℕ) (len : m ≤ h) (small : z ≤ p) :
    p*2^h-z = (p*2^m-z) + (2^(h-m)-1)*(p*2^m) := by
  have le : z ≤ p*2^m := small.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have pow : p*2^h = (2^(h-m)-1+1)*(p*2^m) := by
    rw [Nat.sub_add_cancel (show 1 ≤ 2^(h-m) from Nat.pow_pos (by decide)),Nat.mul_left_comm,
        ← pow_add,Nat.sub_add_cancel len]
  rw [pow,Nat.add_mul,one_mul]
  omega

/-- Even thresholds give the activation budget from the prism bound. -/
theorem even_activation (p B : ℕ) (even : p%2 = 0) (enough : p/2 ≤ B) :
    2*p ≤ (p+1+B)+(p/2-1) := by omega

end Pebbling
#print axioms Pebbling.half_reserve
#print axioms Pebbling.half_spare
#print axioms Pebbling.finite_demand_cutoff
#print axioms Pebbling.interval_blocks
#print axioms Pebbling.even_activation
