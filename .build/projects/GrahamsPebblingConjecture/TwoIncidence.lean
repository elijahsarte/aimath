import NoOverlap
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}
    {C : Config (V × I)}
theorem incidence_bound (k : ℕ) (pos : 0 < k) (X : Finset I) (e : I → ℕ) (N : I → Finset I)
    (many : ∀ i ∈ X, p < e i → k ≤ (N i).card)
    (inside : ∀ i ∈ X, p < e i → N i ⊆ X)
    (price : ∀ i ∈ X, p < e i → ∀ u ∈ N i, e i + e u ≤ 2*p)
    (cap : ∀ u ∈ X, (X.filter fun i => p < e i ∧ u ∈ N i).card ≤ k) :
    (∑ i ∈ X,e i) ≤ X.card*p := by
  let W (i u : I) := if p < e i ∧ u ∈ N i then e i-p else 0
  have row (i) (hi : i ∈ X) : k*(e i-p) ≤ ∑ u ∈ X,W i u := by
    by_cases h : p < e i
    · have eq : X.filter (fun u => u ∈ N i) = N i := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr (inside i hi h)]
      simp only [W,h,true_and,← sum_filter,eq,sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (many i hi h)
    simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  have col (u) (hu : u ∈ X) : (∑ i ∈ X,W i u) ≤ k*(p-e u) := by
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
  have unscaled := Nat.le_of_mul_le_mul_left bound pos
  have eq := sum_congr (s₁ := X) rfl fun i _ =>
    (show e i + (p-e i) = p + (e i-p) by omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at eq
  omega
end Pebbling
#print axioms Pebbling.incidence_bound
