import OddBoundary

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V}

def quota (m : ℕ) := (m-1)/4
def miss (m : ℕ) := if m = 4*quota m+4 then 0 else 1

theorem score_bound (m : ℕ) :
    m + miss m ≤ 4*quota m+4 ∧ miss m ≤ 1 := by
  unfold miss quota
  split <;> omega

def amount (C : Config (V × I)) (i : I) := ∑ x, C (x,i)

omit [DecidableEq V] [DecidableEq I] in
theorem amount_total (C : Config (V × I)) :
    (∑ i, amount C i) = ∑ z, C z := by
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

omit [Fintype I] in
theorem send (f : Row.Frame G r) (C : Config (V × I))
    {i j : I} (edge : H.Adj i j) (large : 5 < amount C i) :
    ∃ D, Produces (G □ H) C D ∧ ∀ k, amount D k + pile i 2 k = amount C k + pile j 1 k := by
  obtain ⟨x,pair⟩ := frame_pair f (fun x => C (x,i)) large
  let R := C - pile (x,i) 2
  have eq : R + pile (x,i) 2 = C := by
    ext z
    apply Nat.sub_add_cancel
    by_cases e : z = (x,i) <;> simp [e,pile,pair]
  have move := (Produces.of_le (G := G □ H) (le_refl R)).add
    (Produces.move (v := (x,i)) (w := (x,j)) (boxProd_adj_right.mpr edge))
  rw [eq] at move
  refine ⟨_,move,?_⟩
  intro k
  conv_rhs => rw [← eq]
  have e (u : I) (n : ℕ) : (∑ v, pile (x,u) n (v,k)) = pile u n k := by
    by_cases h : k = u <;> simp [pile,h]
  simp only [amount,Pi.add_apply,sum_add_distrib,e]
  omega

theorem receivers (H : SimpleGraph I) (m : I → ℕ) (i : I) (d : ℕ) [DecidablePred (H.Adj i)]
    (degree : d ≤ (univ.filter (H.Adj i)).card)
    :
    d + miss (m i) ≤ (∑ k, miss (m k)) +
      (univ.filter (fun k => H.Adj i k ∧ miss (m k) = 0)).card := by
  let s := univ.filter (H.Adj i)
  have ne : i ∉ s := by simp [s]
  have h : miss (m i)+(∑ k ∈ s, miss (m k)) ≤ ∑ k, miss (m k) := by
    rw [← sum_insert (f := fun k => miss (m k)) ne]
    exact sum_le_sum_of_subset (subset_univ _)
  have count : s.card ≤ (∑ k ∈ s, miss (m k)) + (s.filter (fun k => miss (m k) = 0)).card := by
    have hcard : (∑ k ∈ s, if miss (m k) = 0 then 1 else 0) = (s.filter (fun k => miss (m k) = 0)).card := by simp
    rw [← hcard,← sum_add_distrib]
    simpa using (sum_le_sum (s := s) (f := fun _ => 1)
      (g := fun k => miss (m k) + if miss (m k) = 0 then 1 else 0)
      (fun k _ => by split <;> omega))
  rw [show univ.filter (fun k => H.Adj i k ∧ miss (m k) = 0) =
    s.filter (fun k => miss (m k) = 0) by simp [s,filter_filter]]
  change d ≤ s.card at degree
  omega
end Pebbling.Pentagon
