module
public import OverfullConjecture.StarPacking

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I]

/-- Charge each block only to its own eligible indices. Masks may overlap
outside the pool. The same source mask may be used with multiplicity. -/
inductive BlockBound (pool : List I) (ms : List (List I)) :
    (I → Bool) → Nat → Prop where
  | zero (available) : BlockBound pool ms available 0
  | charge (available take : I → Bool) (pack : List (List I)) (d q rest : Nat)
      (source : ∀ m ∈ pack, m ∈ ms)
      (locality : ∀ m ∈ pack, ∀ i ∈ pool, i ∈ m → available i = true ∧ take i = true)
      (cap : ∀ i ∈ pool, take i = true → load i pack ≤ d)
      (large : q * d < pack.length)
      (tail : BlockBound pool ms (fun i => available i && !take i) rest) :
      BlockBound pool ms available (q + 1 + rest)

theorem BlockBound.sound {pool : List I} {ms : List (List I)} {a : I → Bool} {b : Nat}
    (cert : BlockBound pool ms a b) (xs : List I) (sub : ∀ i ∈ xs, i ∈ pool)
    (hit : ∀ m ∈ ms, ∃ i ∈ xs, i ∈ m) :
    b ≤ (xs.filter a).length := by
  induction cert with
  | zero => exact Nat.zero_le _
  | charge a t pack d q rest source locality cap large _ ih =>
    have bound := packing_bound (xs.filter a |>.filter t) pack d (by
      intro i hi
      obtain ⟨ha, ht⟩ := List.mem_filter.mp hi
      exact cap i (sub i (List.mem_filter.mp ha).1) ht) (by
      intro m hm
      obtain ⟨i, hi, him⟩ := hit m (source m hm)
      obtain ⟨ha, ht⟩ := locality m hm i (sub i hi) him
      exact ⟨i, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hi, ha⟩, ht⟩, him⟩)
    have lower : q < ((xs.filter a).filter t).length := by
      exact Nat.lt_of_not_ge fun h =>
        Nat.not_le_of_gt large (Nat.le_trans bound (Nat.mul_le_mul_right d h))
    have split : ((xs.filter a).filter t).length +
        (xs.filter fun i => a i && !t i).length = (xs.filter a).length := by
      clear lower bound ih sub hit
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        cases ha : a i <;> cases ht : t i <;> simp [ha, ht] at * <;> omega
    omega

theorem block_refutation {pool : List I} {ms : List (List I)} {b k : Nat}
    (cert : BlockBound pool ms (fun _ => true) b) (over : k < b) :
    search pool k ms = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨xs, size, sub, hit⟩ := (search_iff _ _ _).mp h
  have lower : b ≤ xs.length := Nat.le_trans (cert.sound xs sub hit) List.filter_sublist.length_le
  omega

theorem blocks_prevent_extension {V : Type} [DecidableEq V] (c : V) (leaves : List V)
    (inside : I → V → Bool) (pool kept : List I) (k b : Nat)
    (free : c ∉ leaves) (center : ∀ i, inside i c = true)
    (live : ∃ v ∈ leaves, ∃ i ∈ pool, inside i v = false)
    (cert : BlockBound pool (residual (constraints inside leaves pool kept) kept)
      (fun _ => true) b) (over : k < b) :
    ¬ Extend (Adj c) (c :: leaves) (pool.map (row inside)) (kept.map (row inside)) k := by
  rw [← search_extend_iff c leaves inside pool kept k free center live,
    block_refutation cert over]
  decide

end OverfullConjecture.Quota.Star
