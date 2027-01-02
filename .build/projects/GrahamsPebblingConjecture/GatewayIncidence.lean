import BranchPayment
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}
    {C : Config (V × I)}

theorem gateway_three (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (bad : ¬ Produces (G □ H) C (pile (r,t) 2)) (S : Finset I) {u : I} (ut : H.Adj u t)
    (heavy : ∀ i ∈ S, p < layerCost C i) (adj : ∀ i ∈ S, H.Adj i u) :
    S.card ≤ 3 := by
  by_contra! many
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by omega)
  have := card_erase_add_one hj
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((S.erase i).erase j).card by omega)
  have := card_erase_add_one hk
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (((S.erase i).erase j).erase k).card by omega)
  simp only [mem_erase] at hj hk hl
  have pay (x y) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :=
    pair_payment two ne (adj x hx) (adj y hy) ut (heavy x hx) (heavy y hy)
  apply bad
  exact two_payments (by simp [hk.1,hk.2.1,hl.2.1,hl.2.2.1]) (pay j i hj.2 hi hj.1) (pay l k hl.2.2.2 hk.2.2 hl.1)

theorem incidence_cost (X : Finset I) (e : I → ℕ) (N : I → Finset I)
    (many : ∀ i ∈ X, p < e i → 3 ≤ (N i).card)
    (inside : ∀ i ∈ X, p < e i → N i ⊆ X)
    (price : ∀ i ∈ X, p < e i → ∀ u ∈ N i, e i + e u ≤ 2*p)
    (cap : ∀ u ∈ X, (X.filter fun i => p < e i ∧ u ∈ N i).card ≤ 3) :
    (∑ i ∈ X,e i) ≤ X.card*p := by
  let W (i u : I) := if p < e i ∧ u ∈ N i then e i-p else 0
  have row (i) (hi : i ∈ X) : 3*(e i-p) ≤ ∑ u ∈ X,W i u := by
    by_cases h : p < e i
    · have eq : X.filter (fun u => u ∈ N i) = N i := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr (inside i hi h)]
      simp only [W,h,true_and,← sum_filter,eq,sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (many i hi h)
    simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  have col (u) (hu : u ∈ X) : (∑ i ∈ X,W i u) ≤ 3*(p-e u) := by
    unfold W
    rw [← sum_filter]
    apply le_trans _ (Nat.mul_le_mul_right _ (cap u hu))
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hx,h,hn⟩ := mem_filter.mp hi
    have := price i hx h u hn
    omega
  have total := sum_le_sum row
  rw [← mul_sum,sum_comm] at total
  have bound := total.trans (sum_le_sum col)
  rw [← mul_sum] at bound
  have eq := sum_congr (s₁ := X) rfl fun i _ =>
    (show e i + (p-e i) = p + (e i-p) by omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at eq
  omega
end Pebbling
#print axioms Pebbling.gateway_three
#print axioms Pebbling.incidence_cost
