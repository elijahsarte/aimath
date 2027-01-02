module

public import Hadamard.Certificates.TemplateSortedUpper
public import Hadamard.Bounds.NonTemplate
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- The size of a finite partition is exactly the sum of its fiber sizes.
theorem labelCount23_sum {b : ℕ} (label : Fin 23 → Fin b) :
    (∑ k, labelCount23 label k) = 23 := by
  have h := Finset.card_eq_sum_card_fiberwise (f := label)
    (s := (Finset.univ : Finset (Fin 23))) (t := (Finset.univ : Finset (Fin b)))
    (by intro i hi; exact Finset.mem_univ (label i))
  simpa [labelCount23] using h.symm

theorem labelCount23_pos {b : ℕ} (label : Fin 23 → Fin b)
    (hs : Function.Surjective label) (k : Fin b) : 0 < labelCount23 label k := by
  obtain ⟨i, hi⟩ := hs k
  apply Finset.card_pos.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem orderedParts_of_monotone {b : ℕ} (f : Fin b → ℕ) (lo : ℕ)
    (hlo : ∀ i, lo ≤ f i) (hm : Monotone f) : OrderedParts lo (List.ofFn f) := by
  induction b generalizing lo with
  | zero => simp [OrderedParts]
  | succ b ih =>
    rw [List.ofFn_succ]
    change lo ≤ f 0 ∧ OrderedParts (f 0) (List.ofFn (fun i : Fin b => f i.succ))
    refine ⟨hlo 0, ih (fun i : Fin b => f i.succ) (f 0) ?_ ?_⟩
    · intro i
      exact hm (Fin.zero_le _)
    · intro i j hij
      exact hm (show i.succ ≤ j.succ from Nat.succ_le_succ hij)

-- Sorting the sizes changes only the names of the occupied blocks.
theorem labelCount23_permute {b : ℕ} (f : Fin 23 → Fin b) (e : Fin b ≃ Fin b) (k : Fin b) :
    labelCount23 (fun i => e.symm (f i)) k = labelCount23 f (e k) := by
  unfold labelCount23
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    calc
      f i = e (e.symm (f i)) := (e.apply_symm_apply _).symm
      _ = e k := congrArg e h
  · intro h
    rw [h, e.symm_apply_apply]

theorem pureGram23_permute_labels {b : ℕ} (f : Fin 23 → Fin b) (e : Fin b ≃ Fin b) :
    pureGram23 (fun i => e.symm (f i)) = pureGram23 f := by
  ext i j
  simp only [pureGram23, Matrix.of_apply, e.symm.injective.eq_iff]

-- Every surjective block labeling can be ordered by its actual fiber sizes.
theorem occupied_pure_template23_upper {b : ℕ} (f : Fin 23 → Fin b)
    (hf : Function.Surjective f) {A : ZMatrix 23} (hA : IsSign A)
    (hG : gram A = pureGram23 f) : score A ≤ 2779447296000000 := by
  let e := Tuple.sort (labelCount23 f)
  let g : Fin 23 → Fin b := fun i => e.symm (f i)
  have hsurj : Function.Surjective g := e.symm.surjective.comp hf
  have hmono : Monotone (labelCount23 g) := by
    intro i j hij
    rw [show labelCount23 g i = labelCount23 f (e i) from labelCount23_permute f e i,
      show labelCount23 g j = labelCount23 f (e j) from labelCount23_permute f e j]
    exact Tuple.monotone_sort (labelCount23 f) hij
  let p := List.ofFn (labelCount23 g)
  have hp : p.length = b := List.length_ofFn
  have ho : OrderedParts 1 p := orderedParts_of_monotone _ 1
    (fun i => labelCount23_pos g hsurj i) hmono
  have hs : p.sum = 23 := by
    change (List.ofFn (labelCount23 g)).sum = 23
    rw [Fin.sum_ofFn]
    exact labelCount23_sum g
  let c : Fin 23 → Fin p.length := fun i => Fin.cast hp.symm (g i)
  have hcount (k : Fin p.length) : labelCount23 c k = labelCount23 g (Fin.cast hp k) := by
    unfold labelCount23
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Fin.cast hp.symm (g i) = k ↔ g i = Fin.cast hp k
    constructor
    · intro h
      have hv := congrArg (fun x : Fin p.length => x.val) h
      exact Fin.ext hv
    · intro h
      have hv := congrArg (fun x : Fin b => x.val) h
      exact Fin.ext hv
  have hc : List.ofFn (labelCount23 c) = p := by
    rw [List.ofFn_congr hp (labelCount23 c)]
    change List.ofFn (fun k : Fin b => labelCount23 c (Fin.cast hp.symm k)) = List.ofFn (labelCount23 g)
    apply congrArg List.ofFn
    funext k
    rw [hcount]
    simp
  have hg : pureGram23 c = pureGram23 g := by
    ext i j
    simp only [pureGram23, Matrix.of_apply, c, Fin.cast_inj]
  apply sorted_pure_template23_upper p c hc ho hs hA
  rw [hg, pureGram23_permute_labels f e]
  exact hG

-- Use the equivalence classes themselves as labels; no ordering assumed.
theorem relation_template23_upper {A : ZMatrix 23} (hA : IsSign A)
    (halphabet : ∀ i j, i ≠ j → gram A i j = -1 ∨ gram A i j = 3)
    (he : Equivalence (nearRelation23 A)) : score A ≤ 2779447296000000 := by
  classical
  let s : Setoid (Fin 23) := ⟨nearRelation23 A, he⟩
  have hq : Function.Surjective (Quotient.mk s) := by
    intro q
    refine Quotient.inductionOn q ?_
    intro i
    exact ⟨i, rfl⟩
  let : Fintype (Quotient s) := Fintype.ofSurjective (Quotient.mk s) hq
  let e := Fintype.equivFin (Quotient s)
  let f : Fin 23 → Fin (Fintype.card (Quotient s)) := fun i => e (Quotient.mk s i)
  have hf : Function.Surjective f := e.surjective.comp hq
  apply occupied_pure_template23_upper f hf hA
  ext i j
  have hrel : f i = f j ↔ nearRelation23 A i j := by
    constructor
    · intro h
      exact Quotient.exact (e.injective h)
    · intro h
      exact congrArg e (Quotient.sound h)
  by_cases hij : i = j
  · subst j
    rw [gram_diag hA]
    norm_num [pureGram23]
  · rcases halphabet i j hij with hm | hm
    · have hn : ¬ nearRelation23 A i j := by
        rintro (h | h)
        · exact hij h
        · omega
      rw [hm]
      simp only [pureGram23, Matrix.of_apply, hij, ite_false, hrel, hn]
    · have hn : nearRelation23 A i j := Or.inr hm
      rw [hm]
      simp only [pureGram23, Matrix.of_apply, hij, ite_false, hrel, hn, ite_true]

-- An above-record matrix cannot have a parity-normalized cluster Gram pattern.
theorem above_record_nonTemplate23 {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2779447296000000 < score A) :
    (∃ i j : Fin 23, i ≠ j ∧ gram (parityMatrix23 A) i j ≠ -1 ∧ gram (parityMatrix23 A) i j ≠ 3) ∨
    (∃ i j k : Fin 23, nearRelation23 (parityMatrix23 A) i j ∧
      nearRelation23 (parityMatrix23 A) j k ∧ ¬ nearRelation23 (parityMatrix23 A) i k) := by
  let B := parityMatrix23 A
  have hB : IsSign B := parityMatrix23_sign hA
  have hsq : (score B)^2 = (score A)^2 := by
    have h := parityMatrix23_det_sq A
    simpa only [score, pow_two, Int.natAbs_mul] using congrArg Int.natAbs h
  by_cases hbad : ∃ i j : Fin 23, i ≠ j ∧ gram B i j ≠ -1 ∧ gram B i j ≠ 3
  · exact Or.inl hbad
  have ha (i j : Fin 23) (hij : i ≠ j) : gram B i j = -1 ∨ gram B i j = 3 := by
    by_contra hn
    push Not at hn
    exact hbad ⟨i,j,hij,hn.1,hn.2⟩
  rcases nonTemplate23_dichotomy B with h | h | h
  · exact False.elim (hbad h)
  · exact Or.inr h
  · have hb := relation_template23_upper hB ha h
    have hh : score B < score A := lt_of_le_of_lt hb hlarge
    have hh' : (score B)^2 < (score A)^2 := pow_lt_pow_left₀ hh (Nat.zero_le _) (by decide)
    rw [hsq] at hh'
    exact False.elim ((lt_irrefl _) hh')

end Hadamard
