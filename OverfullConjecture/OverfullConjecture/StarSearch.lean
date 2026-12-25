module
public import OverfullConjecture.StarBudget

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I]

def residual (ms : List (List I)) (xs : List I) :=
  ms.filter fun m => !(xs.any fun i => decide (i ∈ m))

theorem mem_residual (m : List I) (ms : List (List I)) (xs : List I) :
    m ∈ residual ms xs ↔ m ∈ ms ∧ ∀ i ∈ xs, i ∉ m := by
  simp [residual]

/-- Branch only on eligible indices of the first uncovered mask. -/
def search (pool : List I) : Nat → List (List I) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k+1, m :: ms => m.any fun i =>
      decide (i ∈ pool) && search pool k (residual ms [i])

def Feasible (pool : List I) (k : Nat) (ms : List (List I)) :=
  ∃ xs : List I, xs.length ≤ k ∧ (∀ i ∈ xs, i ∈ pool) ∧
    ∀ m ∈ ms, ∃ i ∈ xs, i ∈ m

theorem search_iff (pool : List I) (k : Nat) (ms : List (List I)) :
    search pool k ms = true ↔ Feasible pool k ms := by
  induction k generalizing ms with
  | zero =>
    cases ms with
    | nil => exact iff_of_true rfl ⟨[], by simp⟩
    | cons m ms => simp [search, Feasible]
  | succ k ih =>
    cases ms with
    | nil => exact iff_of_true rfl ⟨[], by simp⟩
    | cons m ms =>
      simp only [search, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨i, hi, hp, xs, size, sub, hit⟩
        refine ⟨i :: xs, by simpa, by simpa [hp] using sub, ?_⟩
        intro n hn
        by_cases h : i ∈ n
        · exact ⟨i, by simp, h⟩
        have ne : n ≠ m := by rintro rfl; contradiction
        obtain ⟨j, hj, hjn⟩ := hit n ((mem_residual ..).mpr
          ⟨(List.mem_cons.mp hn).resolve_left ne, by simp [h]⟩)
        exact ⟨j, by simp [hj], hjn⟩
      · rintro ⟨xs, size, sub, hit⟩
        obtain ⟨i, hi, him⟩ := hit m (by simp)
        refine ⟨i, him, sub i hi, xs.erase i, ?_, ?_, ?_⟩
        · rw [List.length_erase_of_mem hi]
          omega
        · exact fun j hj => sub j (List.mem_of_mem_erase hj)
        intro n hn
        obtain ⟨hn, miss⟩ := (mem_residual ..).mp hn
        obtain ⟨j, hj, hjn⟩ := hit n (by simp [hn])
        have ne : j ≠ i := by rintro rfl; exact miss j (by simp) hjn
        exact ⟨j, (List.mem_erase_of_ne ne).mpr hj, hjn⟩

variable {V : Type}

/-- Keep only leaves where the pool can miss, but include retained
indices outside the pool in the incidence test. -/
def constraints (inside : I → V → Bool) (leaves : List V) (pool kept : List I) :=
  (leaves.filter fun v => pool.any fun i => !(inside i v)).map fun v =>
    (pool ++ kept).filter fun i => !(inside i v)

theorem search_extend_iff [DecidableEq V] (c : V) (leaves : List V)
    (inside : I → V → Bool) (pool kept : List I) (k : Nat)
    (free : c ∉ leaves) (center : ∀ i, inside i c = true)
    (live : ∃ v ∈ leaves, ∃ i ∈ pool, inside i v = false) :
    search pool k (residual (constraints inside leaves pool kept) kept) = true ↔
    Extend (Adj c) (c :: leaves) (pool.map (row inside)) (kept.map (row inside)) k := by
  rw [search_iff]
  have bridge (xs : List I) (sub : ∀ i ∈ xs, i ∈ pool) :
      Detects (Adj c) (c :: leaves) (pool.map (row inside))
        ((xs ++ kept).map (row inside)) ↔
      ∀ m ∈ residual (constraints inside leaves pool kept) kept, ∃ i ∈ xs, i ∈ m := by
    rw [detects_iff_hit _ _ _ _ _ free center live]
    simp only [mem_residual, constraints, List.mem_map, List.mem_filter,
      List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    constructor
    · rintro hit m ⟨⟨v, ⟨hv, bad⟩, rfl⟩, miss⟩
      obtain ⟨i, hi, h⟩ := hit v hv bad
      have mem : i ∈ pool ++ kept := List.mem_append.mpr
        ((List.mem_append.mp hi).imp_left (sub i))
      have hm : i ∈ (pool ++ kept).filter fun j => !(inside j v) :=
        List.mem_filter.mpr ⟨mem, by simp [h]⟩
      exact ⟨i, (List.mem_append.mp hi).resolve_right (fun e => miss i e hm), hm⟩
    · intro hit v hv bad
      by_cases h : ∃ i ∈ kept, inside i v = false
      · obtain ⟨i, hi, e⟩ := h
        exact ⟨i, by simp [hi], e⟩
      obtain ⟨i, hi, hm⟩ := hit _ ⟨⟨v, ⟨hv, bad⟩, rfl⟩, by
        intro j hj hjm
        exact h ⟨j, hj, by simpa using (List.mem_filter.mp hjm).2⟩⟩
      exact ⟨i, by simp [hi], by simpa using (List.mem_filter.mp hm).2⟩
  constructor
  · rintro ⟨xs, size, sub, hit⟩
    refine ⟨xs.map (row inside), by simpa, ?_, by simpa using (bridge xs sub).mpr hit⟩
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (sub i hi)
  · rintro ⟨ys, size, sub, detect⟩
    obtain ⟨xs, hx, rfl⟩ := lift_rows _ _ _ sub
    exact ⟨xs, by simpa using size, hx, (bridge xs hx).mp (by simpa using detect)⟩

end OverfullConjecture.Quota.Star
