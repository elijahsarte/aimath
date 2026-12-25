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

end OverfullConjecture.Quota
