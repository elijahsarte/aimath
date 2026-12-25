module
public import OverfullConjecture.Basis

@[expose] public section
namespace OverfullConjecture.Quota

variable {V : Type} {E : V → V → Prop} {vs : List V}
    {rows kept : List (Row V)} {k : Nat} {r : Row V} {es : List (V × V)}

/-- The catalog need only contain a submask of each undetected failure. -/
def Catalog (E : V → V → Prop) (vs : List V) (rows kept : List (Row V))
    (ms : List (List (V × V))) : Prop :=
  ∀ m, Packing E vs m → (∃ s ∈ rows, Miss s m) → (∀ s ∈ kept, ¬ Miss s m) →
    ∃ t ∈ ms, (∃ s ∈ rows, Miss s t) ∧ (∀ s ∈ rows, Miss s t → Miss s m)

/-- Dominance on the catalog suffices to discard all other pivot choices. -/
theorem peel_iff {ms : List (List (V × V))}
    (valid : ∀ t ∈ ms, Packing E vs t) (inside : ∀ a ∈ kept, a ∈ rows)
    (cat : Catalog E vs rows kept ms)
    (pack : Packing E vs es) (hr : r ∈ rows) (fail : Miss r es)
    (free : ∀ s ∈ kept, ¬ Miss s es)
    (dom : ∀ s ∈ rows, Miss s es → ∀ t ∈ ms, Miss s t → Miss r t) :
    Extend E vs rows kept (k + 1) ↔ Extend E vs rows (r :: kept) k := by
  rw [extend_branch pack ⟨r, hr, fail⟩ free k]
  refine ⟨?_, fun ok => ⟨r, hr, fail, ok⟩⟩
  rintro ⟨s, hs, bad, extra, len, sub, detect⟩
  refine ⟨extra, len, sub, ?_⟩
  intro m hm violation
  by_cases h : ∃ a ∈ kept, Miss a m
  · obtain ⟨a, ha, miss⟩ := h
    exact ⟨a, by simp [ha], miss⟩
  have clear : ∀ a ∈ kept, ¬ Miss a m := fun a ha f => h ⟨a, ha, f⟩
  obtain ⟨t, ht, broken, lift⟩ := cat m hm violation clear
  -- Detection on a representative requires it to be a packing.
  obtain ⟨a, ha, miss⟩ := detect t (valid t ht) broken
  rcases List.mem_append.mp ha with mem | mem
  · exact ⟨a, List.mem_append_left _ mem, lift a (sub a mem) miss⟩
  rcases List.mem_cons.mp mem with eq | mem
  · subst a
    exact ⟨r, by simp, lift r hr (dom s hs bad t ht miss)⟩
  exact (clear a mem (lift a (inside a mem) miss)).elim

/-- After choosing r, delete its hits. No new representatives are needed. -/
theorem Catalog.dropHits {ms : List (List (V × V))}
    (cat : Catalog E vs rows kept ms) (hr : r ∈ rows) :
    Catalog E vs rows (r :: kept)
      (ms.filter fun t => decide (r.demand ≤ total r.credit t)) := by
  intro m pack bad clear
  obtain ⟨t, ht, broken, lift⟩ := cat m pack bad
    (fun s hs => clear s (List.mem_cons_of_mem _ hs))
  refine ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ?_⟩, broken, lift⟩
  exact Nat.le_of_not_lt fun miss => clear r (by simp) (lift r hr miss)

/-- Lift a residual packing certificate through the same elimination. -/
theorem peel_separated {ms tail : List (List (V × V))}
    (pack : Packing E vs es) (hr : r ∈ rows) (fail : Miss r es)
    (dom : ∀ s ∈ rows, Miss s es → ∀ t ∈ ms, Miss s t → Miss r t)
    (sub : ∀ t ∈ tail, t ∈ ms.filter fun m => decide (r.demand ≤ total r.credit m))
    (sep : Separated E vs rows tail) : Separated E vs rows (es :: tail) := by
  refine .cons pack ⟨r, hr, fail⟩ ?_ sep
  intro s hs miss t ht bad
  obtain ⟨mem, ok⟩ := List.mem_filter.mp (sub t ht)
  exact Nat.not_lt_of_ge (of_decide_eq_true ok) (dom s hs miss t mem bad)

end OverfullConjecture.Quota
