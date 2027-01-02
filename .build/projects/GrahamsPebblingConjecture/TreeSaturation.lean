import TreePrune

namespace Pebbling.RootTree
open Finset

theorem saturated_stock {T : Shape} {h p q E : ℕ} {s y : Fin p → ℕ}
    (ok : Level T h) (pos : 0 < h)
    (input : 2*E ≤ (∑ i, s i) + p*leaves T)
    (sat : p*(waste T - waste (truncate T (h-1))) + p*2^(h-1) + q*(p*2^h) ≤ E)
    (run : ∀ i, Profile T (s i) (y i)) :
    (2*q+1)*p ≤ ∑ i, y i := by
  have bound := columns run
  rw [level_height ok] at bound
  have balance := congrArg (fun n => p*n) (drop_identity ok pos)
  have scale : 2^(h-1)*2 = 2^h := by rw [← pow_succ,Nat.sub_add_cancel pos]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^h by positivity)
  change p * _ = p * _ at balance
  nlinarith only [balance,sat,input,bound,congrArg (fun n => p*n) scale]

theorem saturated_pairs {p q : ℕ} (y : Config (Fin p))
    (order : 8 ≤ p) (quota : 1 ≤ q) (mass : (2*q+1)*p ≤ ∑ i, y i) :
    ∃ Q : Config (Fin p), (∀ i, Q i ≤ y i / 2) ∧ (∑ i, Q i) = 4 ∧
      2*q*p ≤ ∑ i, (y i - 2*Q i) := by
  obtain ⟨keep,large⟩ := TreeQuota.spare q p _ quota order mass
  have b : (∑ i, y i) ≤ 2*(∑ i, y i/2) + p := by
    have le := sum_le_sum (s := univ) (f := y) (g := fun i => 2*(y i/2)+1)
      (fun i _ => by omega)
    simpa [sum_add_distrib,← mul_sum] using le
  obtain ⟨Q,fit,size⟩ := subconfig_of_size (fun i => y i/2) 4 (by omega)
  have eq : (∑ i, (y i - 2*Q i)) + 2*(∑ i, Q i) = ∑ i, y i := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by have hi : Q i ≤ y i / 2 := fit i; omega
  exact ⟨Q,fit,size,by omega⟩

end Pebbling.RootTree
#print axioms Pebbling.RootTree.saturated_stock
#print axioms Pebbling.RootTree.saturated_pairs
