module
public import OverfullConjecture.StarSearch

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I]

/-- Each eligible index outside the core can cover at most one occurrence. -/
def Separated (pool core : List I) (ms : List (List I)) :=
  ms.Pairwise fun m n => ∀ i ∈ pool, i ∈ m → i ∈ n → i ∈ core

theorem length_bound_of_avoids_core {pool core xs : List I} {ms : List (List I)}
    (sep : Separated pool core ms) (sub : ∀ i ∈ xs, i ∈ pool)
    (avoid : ∀ i ∈ xs, i ∉ core) (hit : ∀ m ∈ ms, ∃ i ∈ xs, i ∈ m) :
    ms.length ≤ xs.length := by
  induction ms generalizing xs with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨cross, tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨i, hi, him⟩ := hit m (by simp)
    have bound := ih (xs := xs.erase i) tail
      (fun j hj => sub j (List.mem_of_mem_erase hj))
      (fun j hj => avoid j (List.mem_of_mem_erase hj)) (by
        intro n hn
        obtain ⟨j, hj, hjn⟩ := hit n (by simp [hn])
        have ne : j ≠ i := by
          rintro rfl
          exact avoid j hj (cross n hn j (sub j hj) him hjn)
        exact ⟨j, (List.mem_erase_of_ne ne).mpr hj, hjn⟩)
    rw [List.length_erase_of_mem hi] at bound
    have pos := List.length_pos_of_mem hi
    simp only [List.length_cons]
    omega

/-- Replace a sunflower by its core, leaving arbitrary other constraints intact.
Only intersections inside the pool matter. -/
theorem search_compress (pool core : List I) (block rest : List (List I)) (k : Nat)
    (large : k < block.length) (sep : Separated pool core block)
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
      have bound := length_bound_of_avoids_core sep sub
        (fun i hi hic => miss ⟨i, hi, hic⟩)
        (fun n hn => hit n (List.mem_append.mpr (.inl hn)))
      omega
    exact hit m (List.mem_append.mpr (.inr h))
  · rintro ⟨xs, size, sub, hit⟩
    obtain ⟨i, hi, hic⟩ := hit core (by simp)
    refine ⟨xs, size, sub, ?_⟩
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact ⟨i, hi, common i hic (sub i hi) m h⟩
    exact hit m (by simp [h])

end OverfullConjecture.Quota.Star

namespace OverfullConjecture.Quota.Star

variable {I V : Type} [DecidableEq I] [DecidableEq V]

theorem compressed_extend_iff (c : V) (leaves : List V)
    (inside : I → V → Bool) (pool kept core : List I) (block rest : List (List I)) (k : Nat)
    (free : c ∉ leaves) (center : ∀ i, inside i c = true)
    (live : ∃ v ∈ leaves, ∃ i ∈ pool, inside i v = false)
    (split : residual (constraints inside leaves pool kept) kept = block ++ rest)
    (large : k < block.length) (sep : Separated pool core block)
    (common : ∀ i ∈ core, i ∈ pool → ∀ m ∈ block, i ∈ m) :
    search pool k (core :: rest) = true ↔
    Extend (Adj c) (c :: leaves) (pool.map (row inside)) (kept.map (row inside)) k := by
  rw [← search_extend_iff c leaves inside pool kept k free center live, split,
    search_compress pool core block rest k large sep common]

end OverfullConjecture.Quota.Star
