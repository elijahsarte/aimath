import TreeScalar

namespace Pebbling.RootTree
open Finset

/-- All leaves have the specified depth in the deepest-path skeleton. -/
inductive Level : Shape → ℕ → Prop where
  | tip : Level .tip 0
  | fork {n h : ℕ} {f : Fin (n+1) → Shape} (below : ∀ i, Level (f i) h) :
      Level (.fork n f) (h+1)

def leaves : Shape → ℕ
  | .tip => 1
  | .fork _ f => ∑ i, leaves (f i)

def truncate : Shape → ℕ → Shape
  | .tip, _ => .tip
  | .fork _ _, 0 => .tip
  | .fork n f, k+1 => .fork n (fun i => truncate (f i) k)

theorem level_height {T : Shape} {h : ℕ} (ok : Level T h) : height T = h := by
  induction ok with
  | tip => rfl
  | @fork n h f below ih =>
    simp [height,ih]
    exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (le_sup (f := fun _ => h) (mem_univ (0 : Fin (n+1))))

theorem level_cut {T : Shape} {h : ℕ} (ok : Level T h) :
    Level (truncate T (h-1)) (h-1) := by
  induction ok with
  | tip => exact .tip
  | @fork n h f below ih =>
    cases h with
    | zero => exact .tip
    | succ h => exact .fork ih

theorem pruning_balance {T : Shape} {h : ℕ} (ok : Level T h) (pos : 0 < h) :
    waste T = 2*waste (truncate T (h-1)) + leaves T := by
  induction ok with
  | tip => omega
  | @fork n h f below ih =>
    cases h with
    | zero =>
      have tips (i) : f i = .tip := by
        have := below i
        cases e : f i with
        | tip => rfl
        | fork n g => rw [e] at this; cases this
      simp [waste,truncate,leaves,tips,height]
    | succ h =>
      simp only [Nat.add_sub_cancel,truncate,waste,leaves,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have cut : height (truncate (f i) h) = h := level_height (level_cut (below i))
      rw [cut,level_height (below i),pow_succ,ih i (by omega),Nat.add_sub_cancel]
      omega

theorem drop_identity {T : Shape} {h : ℕ} (ok : Level T h) (pos : 0 < h) :
    2*(waste T - waste (truncate T (h-1))) = waste T + leaves T := by
  have := pruning_balance ok pos
  omega

end Pebbling.RootTree
#print axioms Pebbling.RootTree.drop_identity
