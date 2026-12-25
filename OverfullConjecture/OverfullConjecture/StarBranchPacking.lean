module
public import OverfullConjecture.StarPacking

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I]

/-- Each discarded first choice has its own weighted obstruction. -/
def BranchBlocked (pool : List I) (k : Nat) (ms : List (List I)) (i : I) : Prop :=
  ∃ pack : List (List I), ∃ d : Nat,
    (∀ m ∈ pack, m ∈ residual ms [i]) ∧
    (∀ j ∈ pool, load j pack ≤ d) ∧ k * d < pack.length

theorem blocked_search (pool : List I) (k : Nat) (ms : List (List I)) (i : I)
    (bad : BranchBlocked pool k ms i) :
    search pool k (residual ms [i]) = false := by
  obtain ⟨pack, d, valid, cap, large⟩ := bad
  apply Bool.eq_false_iff.mpr
  intro h
  rw [search_iff] at h
  obtain ⟨xs, size, sub, hit⟩ := h
  have bound := packing_bound xs pack d (fun j hj => cap j (sub j hj))
    (fun m hm => hit m (valid m hm))
  exact Nat.not_le_of_gt large (Nat.le_trans bound (Nat.mul_le_mul_right d size))

private theorem first_choice (pool m : List I) (k : Nat) (ms : List (List I)) :
    search pool (k+1) (m :: ms) = true ↔
      ∃ i ∈ m, i ∈ pool ∧ search pool k (residual ms [i]) = true := by
  simp only [search, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem prune_first (pool m keep : List I) (k : Nat) (ms : List (List I))
    (sub : ∀ i ∈ keep, i ∈ m)
    (bad : ∀ i ∈ m, i ∈ pool → i ∉ keep → BranchBlocked pool k ms i) :
    search pool (k+1) (m :: ms) = search pool (k+1) (keep :: ms) := by
  apply Bool.eq_iff_iff.mpr
  rw [first_choice, first_choice]
  constructor
  · rintro ⟨i, hi, hp, ok⟩
    refine ⟨i, ?_, hp, ok⟩
    apply Classical.byContradiction
    intro miss
    rw [blocked_search pool k ms i (bad i hi hp miss)] at ok
    contradiction
  · rintro ⟨i, hi, hp, ok⟩
    exact ⟨i, sub i hi, hp, ok⟩

variable {V : Type} [DecidableEq V]

theorem pruned_extend_iff (c : V) (leaves : List V)
    (inside : I → V → Bool) (pool kept m keep : List I) (ms : List (List I)) (k : Nat)
    (free : c ∉ leaves) (center : ∀ i, inside i c = true)
    (live : ∃ v ∈ leaves, ∃ i ∈ pool, inside i v = false)
    (split : residual (constraints inside leaves pool kept) kept = m :: ms)
    (sub : ∀ i ∈ keep, i ∈ m)
    (bad : ∀ i ∈ m, i ∈ pool → i ∉ keep → BranchBlocked pool k ms i) :
    search pool (k+1) (keep :: ms) = true ↔
    Extend (Adj c) (c :: leaves) (pool.map (row inside)) (kept.map (row inside)) (k+1) := by
  rw [← search_extend_iff c leaves inside pool kept (k+1) free center live, split,
    prune_first pool m keep k ms sub bad]

end OverfullConjecture.Quota.Star
