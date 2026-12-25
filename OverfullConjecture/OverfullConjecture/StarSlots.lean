module
public import OverfullConjecture.StarPacking

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I]

/-- Even with slack, every chosen index must cover what the other slots cannot. -/
theorem slot_bound (xs pool : List I) (pack : List (List I)) (k d : Nat)
    (size : xs.length ≤ k) (sub : ∀ i ∈ xs, i ∈ pool)
    (cap : ∀ i ∈ pool, load i pack ≤ d)
    (hit : ∀ m ∈ pack, ∃ i ∈ xs, i ∈ m) (i : I) (hi : i ∈ xs) :
    pack.length ≤ load i pack + (k - 1) * d := by
  have bound := packing_bound (xs.erase i) (residual pack [i]) d (by
    intro j hj
    have smaller : (residual pack [i]).Sublist pack := List.filter_sublist
    exact Nat.le_trans (smaller.filter (fun m => decide (j ∈ m))).length_le
      (cap j (sub j (List.mem_of_mem_erase hj)))) (by
    intro m hm
    obtain ⟨hm, miss⟩ := (mem_residual _ _ _).mp hm
    obtain ⟨j, hj, hjm⟩ := hit m hm
    have ne : j ≠ i := by
      rintro rfl
      exact miss j (by simp) hjm
    exact ⟨j, (List.mem_erase_of_ne ne).mpr hj, hjm⟩)
  rw [List.length_erase_of_mem hi] at bound
  rw [load_split i pack]
  exact Nat.add_le_add_left (Nat.le_trans bound
    (Nat.mul_le_mul_right d (Nat.sub_le_sub_right size 1))) _

def pruneSlots (pool : List I) (pack : List (List I)) (k d : Nat) :=
  pool.filter fun i => decide (pack.length ≤ load i pack + (k - 1) * d)

theorem search_pruneSlots (pool : List I) (ms pack : List (List I)) (k d : Nat)
    (source : ∀ m ∈ pack, m ∈ ms) (cap : ∀ i ∈ pool, load i pack ≤ d) :
    search (pruneSlots pool pack k d) k ms = search pool k ms := by
  apply Bool.eq_iff_iff.mpr
  rw [search_iff, search_iff]
  constructor
  · rintro ⟨xs, size, sub, hit⟩
    exact ⟨xs, size, fun i hi => (List.mem_filter.mp (sub i hi)).1, hit⟩
  · rintro ⟨xs, size, sub, hit⟩
    refine ⟨xs, size, ?_, hit⟩
    intro i hi
    exact List.mem_filter.mpr ⟨sub i hi, decide_eq_true
      (slot_bound xs pool pack k d size sub cap (fun m hm => hit m (source m hm)) i hi)⟩

theorem slots_extend_iff {V : Type} [DecidableEq V] (c : V) (leaves : List V)
    (inside : I → V → Bool) (pool kept : List I) (ms pack : List (List I)) (k d : Nat)
    (free : c ∉ leaves) (center : ∀ i, inside i c = true)
    (live : ∃ v ∈ leaves, ∃ i ∈ pool, inside i v = false)
    (eq : residual (constraints inside leaves pool kept) kept = ms)
    (source : ∀ m ∈ pack, m ∈ ms) (cap : ∀ i ∈ pool, load i pack ≤ d) :
    search (pruneSlots pool pack k d) k ms = true ↔
    Extend (Adj c) (c :: leaves) (pool.map (row inside)) (kept.map (row inside)) k := by
  rw [search_pruneSlots pool ms pack k d source cap,
    ← search_extend_iff c leaves inside pool kept k free center live, eq]

end OverfullConjecture.Quota.Star
