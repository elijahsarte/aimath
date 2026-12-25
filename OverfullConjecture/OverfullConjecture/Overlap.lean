module
public import OverfullConjecture.Basis

@[expose] public section
namespace OverfullConjecture.Quota

private theorem cover_count {A B : Type} (hit : A → B → Bool) (cap : Nat)
    (rs : List A) (ms : List B)
    (load : ∀ r ∈ rs, (ms.filter (hit r)).length ≤ cap)
    (cover : ∀ m ∈ ms, ∃ r ∈ rs, hit r m = true) :
    ms.length ≤ rs.length * cap := by
  induction rs generalizing ms with
  | nil =>
    cases ms with
    | nil => simp
    | cons m ms => obtain ⟨_, h, _⟩ := cover m (by simp); simp at h
  | cons r rs ih =>
    let rest := ms.filter (fun m => !(hit r m))
    have bound : rest.length ≤ rs.length * cap := by
      apply ih
      · intro s hs
        exact Nat.le_trans ((List.filter_sublist (p := fun m => !(hit r m)) (l := ms)).filter
          (hit s)).length_le (load s (by simp [hs]))
      · intro m hm
        obtain ⟨mem, free⟩ := List.mem_filter.mp hm
        obtain ⟨s, hs, ok⟩ := cover m mem
        rcases List.mem_cons.mp hs with eq | h
        · subst s; simp [ok] at free
        exact ⟨s, h, ok⟩
    have split : (ms.filter (hit r)).length + rest.length = ms.length := by
      unfold rest
      clear load cover bound
      induction ms with
      | nil => rfl
      | cons m ms ih =>
        cases h : hit r m <;> simp [List.filter, h] <;> omega
    have first := load r (by simp)
    rw [List.length_cons, Nat.succ_mul]
    omega

variable {V : Type} {E : V → V → Prop} {vs : List V}
    {rows kept : List (Row V)} {k cap : Nat}

/-- Repetitions encode integral weights on residual violations. -/
def Witnesses (E : V → V → Prop) (vs : List V) (rows kept : List (Row V))
    (cap : Nat) (ms : List (List (V × V))) : Prop :=
  (∀ m ∈ ms, Packing E vs m ∧ ∃ r ∈ rows, Miss r m) ∧
  (∀ r ∈ kept, ∀ m ∈ ms, ¬ Miss r m) ∧
  (∀ r ∈ rows,
    (ms.filter (fun m => decide (total r.credit m < r.demand))).length ≤ cap)

theorem overlap_bound {ms : List (List (V × V))}
    (cert : Witnesses E vs rows kept cap ms)
    (ok : Extend E vs rows kept k) : ms.length ≤ k * cap := by
  obtain ⟨bad, clear, load⟩ := cert
  obtain ⟨extra, len, sub, detect⟩ := ok
  apply Nat.le_trans _ (Nat.mul_le_mul_right cap len)
  apply cover_count (fun (r : Row V) m => decide (total r.credit m < r.demand))
  · exact fun r hr => load r (sub r hr)
  intro m hm
  obtain ⟨pack, fail⟩ := bad m hm
  obtain ⟨r, hr, miss⟩ := detect m pack fail
  rcases List.mem_append.mp hr with h | h
  · exact ⟨r, h, decide_eq_true miss⟩
  exact (clear r h m hm miss).elim

/-- Each pivot choice may use a different capacity and witness list. -/
theorem branch_obstruction {es : List (V × V)}
    (pack : Packing E vs es) (bad : ∃ r ∈ rows, Miss r es)
    (clear : ∀ r ∈ kept, ¬ Miss r es)
    (branches : ∀ r ∈ rows, Miss r es →
      ∃ c ms, Witnesses E vs rows (r :: kept) c ms ∧ k * c < ms.length) :
    ¬ Extend E vs rows kept (k + 1) := by
  intro ok
  obtain ⟨r, hr, miss, next⟩ := (extend_branch pack bad clear k).mp ok
  obtain ⟨_, _, cert, lt⟩ := branches r hr miss
  exact Nat.not_lt_of_ge (overlap_bound cert next) lt

end OverfullConjecture.Quota
