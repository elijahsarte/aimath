module
public import OverfullConjecture.Basis

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {V I : Type}

def Adj (c x y : V) := (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c)

/-- Each index selects an induced subgraph containing the centre. -/
def row (inside : I → V → Bool) (i : I) : Row V :=
  ⟨fun e => if inside i e.1 && inside i e.2 then 1 else 0, 1⟩

private theorem single [DecidableEq V] {inside : I → V → Bool} {i : I} {c x y : V}
    (hc : inside i c = true) (edge : Adj c x y) :
    Miss (row inside i) [(x,y)] ↔ inside i (if x = c then y else x) = false := by
  rcases edge with ⟨rfl, ne⟩ | ⟨rfl, ne⟩ <;> simp [Miss, total, row, hc, ne]

private theorem empty_tail {c : V} {vs es} (free : c ∉ vs)
    (p : Packing (Adj c) vs es) : es = [] := by
  cases p with
  | empty => rfl
  | take e perm _ =>
    exfalso
    apply free
    apply perm.mem_iff.mpr
    rcases e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

/-- With at least one excluded incidence, hitting the leaf masks also
handles the empty packing. No injectivity of the row map is needed. -/
theorem detects_iff_hit [DecidableEq V] (c : V) (leaves : List V)
    (inside : I → V → Bool) (allRows kept : List I)
    (free : c ∉ leaves) (center : ∀ i, inside i c = true)
    (nontrivial : ∃ v ∈ leaves, ∃ i ∈ allRows, inside i v = false) :
    Detects (Adj c) (c :: leaves) (allRows.map (row inside)) (kept.map (row inside)) ↔
      ∀ v ∈ leaves, (∃ i ∈ allRows, inside i v = false) →
        ∃ j ∈ kept, inside j v = false := by
  constructor
  · rintro detect v hv ⟨i, hi, miss⟩
    have e : Adj c c v := Or.inl ⟨rfl, fun h => free (h ▸ hv)⟩
    have p : Packing (Adj c) (c :: leaves) [(c,v)] :=
      .take e (.cons c (List.perm_cons_erase hv)) (.empty _)
    obtain ⟨r, hr, bad⟩ := detect _ p
      ⟨_, List.mem_map_of_mem hi, (single (center i) e).mpr (by simpa)⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact ⟨j, hj, by simpa using (single (center j) e).mp bad⟩
  · intro hit es pack bad
    cases pack with
    | empty =>
      obtain ⟨v, hv, h⟩ := nontrivial
      obtain ⟨j, hj, _⟩ := hit v hv h
      exact ⟨row inside j, List.mem_map_of_mem hj, by simp [Miss, row, total]⟩
    | @take _ rest x y tail e perm p =>
      have mem : (if x = c then y else x) ∈ leaves ∧ c ∉ rest := by
        rcases e with ⟨rfl, ne⟩ | ⟨rfl, ne⟩
        · simp [perm.cons_inv.mem_iff] at free ⊢
          exact free.2
        · have q := (perm.trans (.swap _ _ _)).cons_inv
          simp [ne, q.mem_iff] at free ⊢
          exact free.2
      have := empty_tail mem.2 p
      subst tail
      obtain ⟨r, hr, fail⟩ := bad
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      obtain ⟨j, hj, miss⟩ := hit _ mem.1 ⟨i, hi, (single (center i) e).mp fail⟩
      exact ⟨_, List.mem_map_of_mem hj, (single (center j) e).mpr miss⟩

end OverfullConjecture.Quota.Star
