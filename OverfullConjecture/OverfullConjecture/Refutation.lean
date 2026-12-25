module
public import OverfullConjecture.Overlap

@[expose] public section
namespace OverfullConjecture.Quota

variable {V : Type} {E : V → V → Prop} {vs : List V}
    {rows kept : List (Row V)} {k : Nat}

/-- A residual counting contradiction, or a pivot with all choices refuted. -/
inductive Refutation (E : V → V → Prop) (vs : List V) (rows : List (Row V)) :
    List (Row V) → Nat → Prop
  | leaf {kept k c ms} (cert : Witnesses E vs rows kept c ms)
      (short : k * c < ms.length) : Refutation E vs rows kept k
  | split {kept k es} (pack : Packing E vs es) (bad : ∃ r ∈ rows, Miss r es)
      (clear : ∀ r ∈ kept, ¬ Miss r es)
      (children : ∀ r ∈ rows, Miss r es → Refutation E vs rows (r :: kept) k) :
      Refutation E vs rows kept (k + 1)

theorem Refutation.sound (tree : Refutation E vs rows kept k) :
    ¬ Extend E vs rows kept k := by
  induction tree with
  | leaf cert short => exact fun ok => Nat.not_lt_of_ge (overlap_bound cert ok) short
  | split pack bad clear _ ih =>
    intro ok
    obtain ⟨r, hr, miss, next⟩ := (extend_branch pack bad clear _).mp ok
    exact ih r hr miss next

/-- Completeness needs only single-witness leaves. No enumeration of packings
or decidable equality on vertices is required. -/
theorem refutation_iff : Refutation E vs rows kept k ↔ ¬ Extend E vs rows kept k := by
  refine ⟨Refutation.sound, ?_⟩
  induction k generalizing kept with
  | zero =>
    intro no
    have fail : ¬ Detects E vs rows kept := fun ok => no ((extend_zero ..).mpr ok)
    unfold Detects at fail
    simp only [Classical.not_forall, not_exists, not_and] at fail
    obtain ⟨es, pack, bad, clear⟩ := fail
    refine .leaf (ms := [es]) (c := 1) ⟨?_, ?_, ?_⟩ (by simp)
    · simpa using And.intro pack bad
    · simpa using clear
    · intro r _
      exact List.filter_sublist.length_le
  | succ k ih =>
    intro no
    have fail : ¬ Detects E vs rows kept :=
      fun ok => no ⟨[], by simp, by simp, by simpa using ok⟩
    unfold Detects at fail
    simp only [Classical.not_forall, not_exists, not_and] at fail
    obtain ⟨es, pack, bad, clear⟩ := fail
    refine .split pack bad clear fun r hr miss => ih fun next => no ?_
    exact (extend_branch pack bad clear k).mpr ⟨r, hr, miss, next⟩

end OverfullConjecture.Quota
