module
public import OverfullConjecture.StarSegments

@[expose] public section
namespace OverfullConjecture.Quota.Star
namespace CliquePlan

/-- None rules out every finite row budget. -/
def fits (q : Option Nat) (m : Nat) := ∃ c ≤ m, q = some c

def joint : Option Nat → Option Nat → Option Nat
  | some x, some y => some (max x y)
  | _, _ => none

private theorem joint_iff (x y : Option Nat) (m : Nat) :
    fits (joint x y) m ↔ fits x m ∧ fits y m := by
  cases x <;> cases y <;> simp [joint, fits, Nat.max_le]

def rowCost (u h : Nat) : Option Nat :=
  if u = 0 then some 0 else if h = 0 then none else some ((u+h-1)/h)

private theorem cost_iff (u h m : Nat) : fits (rowCost u h) m ↔ u ≤ h*m := by
  by_cases hu : u = 0
  · simp [rowCost, hu, fits]
  by_cases hh : h = 0
  · simp [rowCost, hu, hh, fits]
  simp only [rowCost, ite_eq_right hu, ite_eq_right hh, fits, Option.some.injEq]
  have e : (u+h-1)/h ≤ m ↔ u ≤ h*m := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_comm m h]
    omega
  rw [← e]
  exact ⟨fun ⟨_, le, eq⟩ => eq.symm ▸ le, fun le => ⟨_, le, rfl⟩⟩

def segmentRows (p r b s a : Nat) :=
  let g := gain p r a
  let t := gain p r (a+1) - g
  rowCost (b*(t+1)-t*s) (g-t*a)

private theorem segment_iff (p r b s a m : Nat) :
    fits (segmentRows p r b s a) m ↔ b ≤ segment p r m s a := by
  unfold segmentRows segment
  dsimp only
  rw [cost_iff, Nat.le_div_iff_mul_le (by omega)]
  omega

def minimumRows (p r b s : Nat) :=
  joint (rowCost (b-s) 0) (joint (rowCost b p)
    (joint (segmentRows p r b s 0)
      (joint (segmentRows p r b s (min 1 p)) (segmentRows p r b s (p/r-1)))))

theorem minimumRows_iff {k n m b s : Nat} :
    (∃ l ≤ m, ∃ w ≤ s, CliquePlan k n l b w) ↔
    let r := 2^(k+1)
    fits (minimumRows (peak n r) r b s) m := by
  rw [capacity_iff, capacity_short]
  simp only [minimumRows, joint_iff, segment_iff, cost_iff, shortBound,
    Nat.le_min, Nat.zero_mul, Nat.sub_eq_zero_iff_le, Nat.le_zero]
  omega

end CliquePlan

open CliquePlan in
theorem Ranked.minimumRows_iff {I : Type} [DecidableEq I] {pool : List I}
    {ms : List (List I)} (k m d b : Nat) (nd : pool.Nodup)
    (lo : 2 ≤ pool.length) (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms) :
    (∃ rows : List ((I → Bool) × Nat), rows.length ≤ m ∧
      (rows.map Prod.snd).sum = b ∧
      (∀ x ∈ rows, Ranked pool ms (k+1) x.1 x.2) ∧
      ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ d) ↔
    let r := 2^(k+1)
    fits (minimumRows (peak pool.length r) r b (pool.length*d)) m := by
  rw [Ranked.clique_plan_iff k m d b nd lo rob pairs, CliquePlan.minimumRows_iff]

end OverfullConjecture.Quota.Star
