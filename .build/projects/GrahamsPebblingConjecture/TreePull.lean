import TreeExtract

namespace Pebbling.RootTree
open Finset
variable {T : Shape} {I : Type*} [Fintype I] [DecidableEq I]

def totalUnits (a : I → Load T) := ∑ i, units (a i)

inductive Pull : ℕ → (I → Load T) → (I → Load T) → Prop where
  | nil (a : I → Load T) : Pull 0 a a
  | cons {k : ℕ} {a b : I → Load T} {x y : Load T} (i : I)
      (split : Split (a i) x y) (supply : greedy x = 2)
      (next : Pull k (Function.update a i y) b) : Pull (k+1) a b

theorem pull_pairs (R p : ℕ) (card : Fintype.card I ≤ p)
    (scalar : ∀ a : Load T, R < units a → 2 ≤ greedy a)
    (k : ℕ) (a : I → Load T)
    (large : p*R + k*2^height T < totalUnits a) :
    ∃ b, Pull k a b ∧ p*R < totalUnits b := by
  induction k generalizing a with
  | zero => exact ⟨a,.nil a,by simpa using large⟩
  | succ k ih =>
    have ex : ∃ i, R < units (a i) := by
      by_contra! small
      have h := sum_le_sum (s := univ) fun i _ => small i
      rw [sum_const,card_univ,smul_eq_mul] at h
      have := h.trans (Nat.mul_le_mul_right R card)
      unfold totalUnits at large
      omega
    obtain ⟨i,hi⟩ := ex
    obtain ⟨x,y,split,hit,loss⟩ := extract_pair (a i) (scalar _ hi)
    have le : totalUnits a ≤ totalUnits (Function.update a i y) + 2^height T := by
      unfold totalUnits
      rw [← add_sum_erase _ _ (mem_univ i),
          ← add_sum_erase univ (fun j => units (Function.update a i y j)) (mem_univ i)]
      have eq := sum_congr (s₁ := univ.erase i) (f := fun j => units (Function.update a i y j))
        (g := fun j => units (a j)) rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [eq,Function.update_self]
      omega
    rw [Nat.succ_mul] at large
    obtain ⟨b,rest,big⟩ := ih (Function.update a i y) (by omega)
    exact ⟨b,.cons i split hit rest,big⟩

theorem branch_budget (R M p δ : ℕ) (cap : δ ≤ p) (pos : 1 ≤ M) :
    p*R+δ*M ≤ p*(R+M-1)+δ := by
  have e : R+M-1 = R+(M-1) := by omega
  rw [e,Nat.mul_add]
  have le := Nat.mul_le_mul_right (M-1) cap
  have eq : δ*(M-1)+δ=δ*M := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
  omega

end Pebbling.RootTree
#print axioms Pebbling.RootTree.pull_pairs
#print axioms Pebbling.RootTree.branch_budget
