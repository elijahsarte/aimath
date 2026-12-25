module
public import OverfullConjecture.Star

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type}

abbrev Vertex (I : Type) := Option (List I × Bool)

def twins : List (List I) → List (Vertex I)
  | [] => []
  | m :: ms => some (m, false) :: some (m, true) :: twins ms

theorem mem_twins (m : List I) (b : Bool) (ms : List (List I)) :
    some (m,b) ∈ twins ms ↔ m ∈ ms := by
  induction ms with
  | nil => simp [twins]
  | cons a ms ih => cases b <;> simp [twins, ih]

theorem free_twins (ms : List (List I)) : none ∉ twins ms := by
  induction ms <;> simp_all [twins]

theorem simple_twins {ms : List (List I)} (h : ms.Nodup) :
    (none :: twins ms).Nodup := by
  simp only [List.nodup_cons, free_twins]
  induction ms with
  | nil => simp [twins]
  | cons m ms ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp h
    simp [twins, mem_twins, fresh, ih tail]

private theorem lift_rows {A B : Type} (f : A → B) (xs : List A) (ys : List B)
    (h : ∀ y ∈ ys, y ∈ xs.map f) :
    ∃ zs : List A, (∀ z ∈ zs, z ∈ xs) ∧ zs.map f = ys := by
  induction ys with
  | nil => exact ⟨[], by simp⟩
  | cons y ys ih =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h y (by simp))
    obtain ⟨zs, sub, eq⟩ := ih fun z hz => h z (by simp [hz])
    exact ⟨x :: zs, by simpa [hx] using sub, by simp [eq]⟩

variable [DecidableEq I]

def accepts (i : I) : Vertex I → Bool
  | none => true
  | some (m, _) => decide (i ∉ m)

theorem odd_order (i : I) (ms : List (List I)) :
    ((none :: twins ([] :: ms)).filter (accepts i)).length =
      3 + 2 * (ms.filter fun m => decide (i ∉ m)).length := by
  have aux : ((twins ms).filter (accepts i)).length =
      2 * (ms.filter fun m => decide (i ∉ m)).length := by
    induction ms with
    | nil => simp [twins]
    | cons m ms ih =>
      by_cases h : i ∈ m <;> simp [twins, accepts, h] at ih ⊢ <;> omega
  rw [← aux, twins, List.filter_cons, List.filter_cons, List.filter_cons]
  simp [accepts] <;> omega

/-- Row extensions and index extensions have exactly the same feasible budgets. -/
theorem budget_iff (ms : List (List I)) (pool kept : List I) (k : Nat)
    (live : ms ≠ []) (covered : ∀ m ∈ ms, ∃ i ∈ pool, i ∈ m) :
    Extend (Adj none) (none :: twins ([] :: ms))
      (pool.map (row accepts)) (kept.map (row accepts)) k ↔
    ∃ extra : List I, extra.length ≤ k ∧ (∀ i ∈ extra, i ∈ pool) ∧
      ∀ m ∈ ms, ∃ i ∈ extra ++ kept, i ∈ m := by
  have witness : ∃ v ∈ twins ([] :: ms), ∃ i ∈ pool, accepts i v = false := by
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ms live
    obtain ⟨i, hi, hit⟩ := covered m hm
    exact ⟨some (m,true), (mem_twins ..).mpr (by simp [hm]), i, hi, by simp [accepts, hit]⟩
  have bridge (xs : List I) :
      Detects (Adj none) (none :: twins ([] :: ms)) (pool.map (row accepts))
        ((xs ++ kept).map (row accepts)) ↔
      ∀ m ∈ ms, ∃ i ∈ xs ++ kept, i ∈ m := by
    rw [detects_iff_hit _ _ _ _ _ (free_twins _) (fun _ => rfl) witness]
    constructor
    · intro h m hm
      obtain ⟨i, hi, hit⟩ := covered m hm
      obtain ⟨j, hj, miss⟩ := h (some (m,true)) ((mem_twins ..).mpr (by simp [hm]))
        ⟨i, hi, by simp [accepts, hit]⟩
      exact ⟨j, hj, by simpa [accepts] using miss⟩
    · rintro hit (_ | ⟨m,b⟩) hv ⟨i, _, miss⟩
      · contradiction
      rcases List.mem_cons.mp ((mem_twins ..).mp hv) with rfl | hm
      · simp [accepts] at miss
      obtain ⟨j, hj, h⟩ := hit m hm
      exact ⟨j, hj, by simp [accepts, h]⟩
  constructor
  · rintro ⟨ys, size, sub, detect⟩
    obtain ⟨xs, hx, rfl⟩ := lift_rows _ _ _ sub
    exact ⟨xs, by simpa using size, hx, (bridge xs).mp (by simpa using detect)⟩
  · rintro ⟨xs, size, sub, hit⟩
    refine ⟨xs.map (row accepts), by simpa, ?_, by simpa using (bridge xs).mpr hit⟩
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (sub i hi)

end OverfullConjecture.Quota.Star
