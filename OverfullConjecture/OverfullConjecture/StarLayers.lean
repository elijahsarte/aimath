module
public import OverfullConjecture.StarBlocks

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I]

/-- The children may overlap and may be repeated. Only pool indices count. -/
inductive LayerBound (pool : List I) (ms : List (List I)) :
    (I → Bool) → Nat → Prop where
  | base {a b} (cert : BlockBound pool ms a b) : LayerBound pool ms a b
  | combine (a : I → Bool) (rows : List ((I → Bool) × Nat)) (d q : Nat)
      (children : ∀ r ∈ rows, LayerBound pool ms r.1 r.2)
      (cap : ∀ i ∈ pool, (rows.filter fun r => r.1 i).length ≤ if a i then d else 0)
      (large : q * d < (rows.map Prod.snd).sum) :
      LayerBound pool ms a (q + 1)

omit [DecidableEq I] in
private theorem count_cons (i : I) (xs : List I) (rows : List ((I → Bool) × Nat)) :
    (rows.map fun r => ((i :: xs).filter r.1).length).sum =
    (rows.map fun r => (xs.filter r.1).length).sum +
      (rows.filter fun r => r.1 i).length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.1 i <;> simp [h] <;> omega

theorem LayerBound.sound {pool : List I} {ms : List (List I)} {a : I → Bool} {b : Nat}
    (cert : LayerBound pool ms a b) (xs : List I) (sub : ∀ i ∈ xs, i ∈ pool)
    (hit : ∀ m ∈ ms, ∃ i ∈ xs, i ∈ m) :
    b ≤ (xs.filter a).length := by
  induction cert with
  | base c => exact c.sound xs sub hit
  | combine a rows d q children cap large ih =>
    have lo : (rows.map Prod.snd).sum ≤
        (rows.map fun r => (xs.filter r.1).length).sum := by
      clear cap large children
      induction rows with
      | nil => exact Nat.le_refl _
      | cons r rs tail =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (ih r (by simp)) (tail fun s hs => ih s (by simp [hs]))
    have hi : (rows.map fun r => (xs.filter r.1).length).sum ≤
        (xs.filter a).length * d := by
      clear lo ih hit
      induction xs with
      | nil =>
        clear children cap large
        induction rows <;> simp_all
      | cons i xs tail =>
        rw [count_cons]
        have step := Nat.add_le_add (tail fun j hj => sub j (by simp [hj]))
          (cap i (sub i (by simp)))
        cases h : a i <;> simpa [h, Nat.succ_mul] using step
    exact Nat.lt_of_not_ge fun h =>
      Nat.not_le_of_gt large (Nat.le_trans lo (Nat.le_trans hi (Nat.mul_le_mul_right d h)))

theorem layer_refutation {pool : List I} {ms : List (List I)} {b k : Nat}
    (cert : LayerBound pool ms (fun _ => true) b) (over : k < b) :
    search pool k ms = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨xs, size, sub, hit⟩ := (search_iff _ _ _).mp h
  exact Nat.not_le_of_gt over (Nat.le_trans (cert.sound xs sub hit)
    (Nat.le_trans List.filter_sublist.length_le size))


def remaining (kept : List I) (i : I) := decide (i ∉ kept)

omit [DecidableEq I] in
private theorem filter_short (p : I → Bool) (xs : List I) (i : I)
    (mem : i ∈ xs) (miss : p i = false) :
    (xs.filter p).length < xs.length := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · simpa [miss] using Nat.lt_succ_of_le
        (List.filter_sublist (p := p) (l := xs)).length_le
    · specialize ih h
      cases hp : p j <;> simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;> omega

omit [DecidableEq I] in
private theorem constant_sum (xs : List I) (q : Nat) :
    (xs.map fun _ => q).sum = q * xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp [ih, Nat.mul_succ, Nat.add_comm]

/-- Lift every failed residual search back to the original masks.
The pool list can contain duplicates, even among already kept indices. -/
theorem layer_complete (pool kept : List I) (ms : List (List I)) (k : Nat)
    (fail : search pool k (residual ms kept) = false) :
    LayerBound pool ms (remaining kept) (k + 1) := by
  induction k generalizing kept with
  | zero =>
    obtain ⟨m, hm⟩ : ∃ m, m ∈ residual ms kept := by
      cases h : residual ms kept with
      | nil => simp [h, search] at fail
      | cons m tail => exact ⟨m, by simp⟩
    obtain ⟨src, avoid⟩ := (mem_residual _ _ _).mp hm
    apply LayerBound.base
    exact BlockBound.charge _ (fun _ => true) [m] 1 0 0
      (by simpa using src)
      (by intro n hn i _ hi
          obtain rfl := List.mem_singleton.mp hn
          exact ⟨decide_eq_true fun h => avoid i h hi, rfl⟩)
      (by intro i _ _; exact List.filter_sublist.length_le)
      (by simp) (.zero _)
  | succ k ih =>
    by_cases empty : pool = []
    · subst pool
      cases h : residual ms kept with
      | nil => simp [h, search] at fail
      | cons m tail =>
        have src := ((mem_residual m ms kept).mp (by simp [h])).1
        exact .base (.charge _ (fun _ => true) [m] 0 (k+1) 0
          (by simpa using src) (by simp) (by simp) (by simp) (.zero _))
    let rows := pool.map fun i => (remaining (i :: kept), k+1)
    apply LayerBound.combine _ rows (pool.length - 1) (k+1)
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      apply ih
      apply Bool.eq_false_iff.mpr
      intro ok
      obtain ⟨xs, size, sub, hit⟩ := (search_iff _ _ _).mp ok
      suffices search pool (k+1) (residual ms kept) = true by rw [fail] at this; contradiction
      apply (search_iff _ _ _).mpr
      refine ⟨i :: xs, by simp [size], ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · exact hi
        exact sub j h
      intro m hm
      by_cases inside : i ∈ m
      · exact ⟨i, by simp, inside⟩
      obtain ⟨src, avoid⟩ := (mem_residual _ _ _).mp hm
      obtain ⟨j, hj, hmj⟩ := hit m ((mem_residual _ _ _).mpr
        ⟨src, by simpa using And.intro inside avoid⟩)
      exact ⟨j, by simp [hj], hmj⟩
    · intro i hi
      by_cases old : i ∈ kept
      · simp [rows, List.filter_map, remaining, old, Function.comp_def, List.filter_eq_nil_iff]
      have short := filter_short (fun j => remaining (j :: kept) i) pool i hi
        (by simp [remaining])
      simp only [rows, List.filter_map, List.length_map, Function.comp_def]
      rw [show remaining kept i = true by simp [remaining, old]]
      simp only [ite_true]
      omega
    · simp only [rows, List.map_map, Function.comp_def, constant_sum]
      have pos : 0 < pool.length := List.length_pos_iff.mpr empty
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem layer_iff (pool : List I) (ms : List (List I)) (k : Nat) :
    search pool k ms = false ↔ LayerBound pool ms (fun _ => true) (k + 1) := by
  constructor
  · intro h
    have eq : residual ms [] = ms := List.filter_eq_self.mpr (by simp)
    have all : remaining (I := I) [] = fun _ => true := by funext i; simp [remaining]
    rw [← all]
    exact layer_complete pool [] ms k (by rw [eq]; exact h)
  exact fun cert => layer_refutation cert (Nat.lt_succ_self k)

theorem layer_extension_iff {V : Type} [DecidableEq V] (c : V) (leaves : List V)
    (inside : I → V → Bool) (pool kept : List I) (k : Nat)
    (free : c ∉ leaves) (center : ∀ i, inside i c = true)
    (live : ∃ v ∈ leaves, ∃ i ∈ pool, inside i v = false) :
    (¬ Extend (Adj c) (c :: leaves) (pool.map (row inside)) (kept.map (row inside)) k) ↔
      LayerBound pool (residual (constraints inside leaves pool kept) kept)
        (fun _ => true) (k + 1) := by
  rw [← search_extend_iff c leaves inside pool kept k free center live, ← layer_iff]
  simp

end OverfullConjecture.Quota.Star
