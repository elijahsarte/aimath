module
public import OverfullConjecture.Quota

@[expose] public section
namespace OverfullConjecture.Quota

variable {V : Type} {E : V → V → Prop} {vs : List V}

def Miss (r : Row V) (es : List (V × V)) : Prop :=
  total r.credit es < r.demand

/-- A retained list must detect every packing that violates any original row. -/
def Detects (E : V → V → Prop) (vs : List V) (rows kept : List (Row V)) : Prop :=
  ∀ es, Packing E vs es → (∃ r ∈ rows, Miss r es) → ∃ r ∈ kept, Miss r es

theorem detects_iff (rows kept : List (Row V)) :
    Detects E vs rows kept ↔
    ∀ es, Packing E vs es → (∀ r ∈ kept, r.demand ≤ total r.credit es) →
      ∀ r ∈ rows, r.demand ≤ total r.credit es := by
  constructor
  · intro h es pack ok r hr
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨s, hs, fail⟩ := h es pack ⟨r, hr, bad⟩
    exact Nat.not_lt_of_ge (ok s hs) fail
  · rintro h es pack ⟨r, hr, fail⟩
    apply Classical.byContradiction
    intro none
    refine Nat.not_lt_of_ge (h es pack (fun s hs => ?_) r hr) fail
    exact Nat.le_of_not_lt fun bad => none ⟨s, hs, bad⟩

/-- Can the current list be completed within the remaining budget? -/
def Extend (E : V → V → Prop) (vs : List V) (rows kept : List (Row V)) (k : Nat) :=
  ∃ extra : List (Row V), extra.length ≤ k ∧ (∀ r ∈ extra, r ∈ rows) ∧
    Detects E vs rows (extra ++ kept)

theorem extend_zero (rows kept : List (Row V)) :
    Extend E vs rows kept 0 ↔ Detects E vs rows kept := by
  constructor
  · rintro ⟨extra, h, _, ok⟩
    have : extra = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simpa [this] using ok
  · exact fun h => ⟨[], by simp, by simp, h⟩

/-- Branch only on rows missed by one still undetected packing. -/
theorem extend_branch {rows kept : List (Row V)} {es : List (V × V)}
    (pack : Packing E vs es) (bad : ∃ r ∈ rows, Miss r es)
    (clear : ∀ r ∈ kept, ¬ Miss r es) (k : Nat) :
    Extend E vs rows kept (k+1) ↔
      ∃ r ∈ rows, Miss r es ∧ Extend E vs rows (r :: kept) k := by
  constructor
  · rintro ⟨extra, len, sub, ok⟩
    obtain ⟨r, hr, fail⟩ := ok es pack bad
    have he := (List.mem_append.mp hr).resolve_right (fun h => clear r h fail)
    refine ⟨r, sub r he, fail, ?_⟩
    obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp he
    refine ⟨a ++ b, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons] at len ⊢
      omega
    · intro s hs
      apply sub
      simp at hs ⊢
      grind
    · intro m hm hm'
      obtain ⟨s, hs, f⟩ := ok m hm hm'
      refine ⟨s, ?_, f⟩
      simp at hs ⊢
      grind
  · rintro ⟨r, hr, _, extra, len, sub, ok⟩
    refine ⟨extra ++ [r], by simp [len], ?_, ?_⟩
    · intro s hs
      simp at hs
      grind
    · simpa using ok

/-- A packing missing exactly one original row forces it into every basis. -/
theorem forced_row {rows kept : List (Row V)} {es : List (V × V)} {r : Row V}
    (pack : Packing E vs es) (hr : r ∈ rows) (fail : Miss r es)
    (only : ∀ s ∈ rows, Miss s es → s = r)
    (sub : ∀ s ∈ kept, s ∈ rows) (ok : Detects E vs rows kept) : r ∈ kept := by
  obtain ⟨s, hs, bad⟩ := ok es pack ⟨r, hr, fail⟩
  exact only s (sub s hs) bad ▸ hs

end OverfullConjecture.Quota
