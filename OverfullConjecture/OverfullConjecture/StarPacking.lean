module
public import OverfullConjecture.StarSearch

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I]

/-- Repeated masks encode integer weights. -/
def load (i : I) (ms : List (List I)) : Nat :=
  (ms.filter fun m => decide (i ∈ m)).length

theorem load_split (i : I) (ms : List (List I)) :
    ms.length = load i ms + (residual ms [i]).length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases h : i ∈ m <;> simp [load, residual, h] at ih ⊢ <;> omega

theorem packing_bound (xs : List I) (ms : List (List I)) (d : Nat)
    (cap : ∀ i ∈ xs, load i ms ≤ d)
    (hit : ∀ m ∈ ms, ∃ i ∈ xs, i ∈ m) :
    ms.length ≤ xs.length * d := by
  induction xs generalizing ms with
  | nil => cases ms with
    | nil => simp
    | cons m ms => simpa using hit m (by simp)
  | cons i xs ih =>
    have tail := ih (residual ms [i]) (by
      intro j hj
      apply Nat.le_trans _ (cap j (by simp [hj]))
      have sub : (residual ms [i]).Sublist ms := List.filter_sublist
      exact (sub.filter (fun m => decide (j ∈ m))).length_le
      ) (by
      intro m hm
      obtain ⟨hm, miss⟩ := (mem_residual _ _ _).mp hm
      obtain ⟨j, hj, hjm⟩ := hit m hm
      rcases List.mem_cons.mp hj with rfl | h
      · exact False.elim (miss j (by simp) hjm)
      exact ⟨j, h, hjm⟩)
    rw [load_split i ms, List.length_cons, Nat.succ_mul]
    have head := cap i (by simp)
    omega

/-- The packing may use any original constraints with arbitrary multiplicities.
Only masks containing the entire eligible core need to be deleted. -/
theorem packing_compress (pool core : List I) (block rest pack : List (List I)) (k d : Nat)
    (source : ∀ m ∈ pack, m ∈ block ++ rest)
    (cap : ∀ i ∈ pool, i ∉ core → load i pack ≤ d)
    (large : k * d < pack.length)
    (common : ∀ i ∈ core, i ∈ pool → ∀ m ∈ block, i ∈ m) :
    search pool k (block ++ rest) = search pool k (core :: rest) := by
  apply Bool.eq_iff_iff.mpr
  rw [search_iff, search_iff]
  constructor
  · rintro ⟨xs, size, sub, hit⟩
    refine ⟨xs, size, sub, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | h
    · apply Classical.byContradiction
      intro miss
      have bound := packing_bound xs pack d
        (fun i hi => cap i (sub i hi) (fun hic => miss ⟨i, hi, hic⟩))
        (fun n hn => hit n (source n hn))
      exact Nat.not_le_of_gt large (Nat.le_trans bound (Nat.mul_le_mul_right d size))
    exact hit m (List.mem_append.mpr (.inr h))
  · rintro ⟨xs, size, sub, hit⟩
    obtain ⟨i, hi, hic⟩ := hit core (by simp)
    refine ⟨xs, size, sub, ?_⟩
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact ⟨i, hi, common i hic (sub i hi) m h⟩
    exact hit m (by simp [h])

variable {V : Type} [DecidableEq V]

theorem packing_extend_iff (c : V) (leaves : List V)
    (inside : I → V → Bool) (pool kept core : List I)
    (block rest cert : List (List I)) (k d : Nat)
    (free : c ∉ leaves) (center : ∀ i, inside i c = true)
    (live : ∃ v ∈ leaves, ∃ i ∈ pool, inside i v = false)
    (split : residual (constraints inside leaves pool kept) kept = block ++ rest)
    (valid : ∀ m ∈ cert, m ∈ block ++ rest)
    (cap : ∀ i ∈ pool, i ∉ core → load i cert ≤ d)
    (large : k * d < cert.length)
    (common : ∀ i ∈ core, i ∈ pool → ∀ m ∈ block, i ∈ m) :
    search pool k (core :: rest) = true ↔
    Extend (Adj c) (c :: leaves) (pool.map (row inside)) (kept.map (row inside)) k := by
  rw [← search_extend_iff c leaves inside pool kept k free center live, split,
    packing_compress pool core block rest cert k d valid cap large common]

end OverfullConjecture.Quota.Star
