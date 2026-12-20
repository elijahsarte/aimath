import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- OpenAI Codex. Construct temporary pairs by induction on their number. -/
namespace Overfull.OddDeficits

variable {α : Type} [DecidableEq α]

def degree : List (α × α) → α → Nat
  | [], _ => 0
  | (a,b) :: es, i => degree es i + (if i = a then 1 else 0) + (if i = b then 1 else 0)

def Realized (s : Finset α) (d : α → Nat) (L : Nat) (es : List (α × α)) : Prop :=
  es.length = L ∧ (∀ e ∈ es, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2) ∧
    ∀ i ∈ s, degree es i = d i

theorem step (s : Finset α) (d : α → Nat) (L : Nat)
    (total : ∑ i ∈ s, d i = 2*(L+1)) (cap : ∀ i ∈ s, d i ≤ L+1)
    (a b : α) (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b)
    (pa : 0 < d a) (pb : 0 < d b)
    (rest : ∀ i ∈ s, i ≠ a → i ≠ b → d i ≤ L)
    (ih : ∀ f : α → Nat, ∑ i ∈ s, f i = 2*L → (∀ i ∈ s, f i ≤ L) →
      ∃ es, Realized s f L es) :
    ∃ es, Realized s d (L+1) es ∧ es.head? = some (a,b) := by
  let f := fun i => d i - (if i = a then 1 else 0) - (if i = b then 1 else 0)
  have eq : ∀ i, f i + (if i = a then 1 else 0) + (if i = b then 1 else 0) = d i := by
    intro i
    dsimp [f]
    by_cases hi : i = a
    · subst i
      simp [ne]
      omega
    by_cases hj : i = b
    · subst i
      simp [hi]
      omega
    simp [hi,hj]
  have sum : ∑ i ∈ s, f i = 2*L := by
    have h : ∑ i ∈ s, (f i + (if i = a then 1 else 0) + (if i = b then 1 else 0)) =
        2*(L+1) := by simp only [eq, total]
    have single : ∀ v ∈ s, (∑ i ∈ s, if i = v then 1 else 0 : Nat) = 1 := by
      intro v hv
      rw [← Finset.sum_erase_add _ _ hv]
      have z : (∑ i ∈ s.erase v, if i = v then 1 else 0 : Nat) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact ite_eq_right (Finset.mem_erase.mp hi).1
      simp [z]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, single a ha, single b hb] at h
    omega
  have bound : ∀ i ∈ s, f i ≤ L := by
    intro i hi
    have e := eq i
    have c := cap i hi
    by_cases h : i = a
    · simp [h] at e c ⊢
      omega
    by_cases j : i = b
    · simp [j] at e c ⊢
      omega
    have := rest i hi h j
    simp [h,j] at e
    omega
  obtain ⟨es, len, edges, deg⟩ := ih f sum bound
  refine ⟨(a,b)::es, ⟨by simp [len], ?_, ?_⟩, rfl⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨ha,hb,ne⟩
    · exact edges e h
  · intro i hi
    rw [degree, deg i hi, eq]

theorem pair (s : Finset α) (L : Nat) (d : α → Nat)
    (total : ∑ i ∈ s, d i = 2*L) (cap : ∀ i ∈ s, d i ≤ L) :
    ∃ es, Realized s d L es := by
  induction L generalizing d with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    intro i hi
    exact (Nat.eq_zero_of_le_zero (cap i hi)).symm
  | succ L ih =>
    have nonempty : s.Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.mp h] at total
    obtain ⟨a,ha,hmax⟩ := s.exists_max_image d nonempty
    have first := Finset.sum_erase_add _ d ha
    have ca := cap a ha
    have hn : (s.erase a).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at first
      omega
    obtain ⟨b,hb,second⟩ := (s.erase a).exists_max_image d hn
    obtain ⟨hne, hbs⟩ := Finset.mem_erase.mp hb
    have pb : 0 < d b := by
      by_contra h
      have z : ∑ i ∈ s.erase a, d i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := second i hi
        omega
      omega
    have ab := hmax b hbs
    have rest : ∀ i ∈ s, i ≠ a → i ≠ b → d i ≤ L := by
      intro i hi ia ib
      have mem := Finset.mem_erase.mpr ⟨ia,hi⟩
      have le := second i mem
      have next := Finset.sum_erase_add _ d hb
      have last := Finset.sum_erase_add _ d (Finset.mem_erase.mpr ⟨ib,mem⟩)
      omega
    obtain ⟨es, h, _⟩ := step s d L total cap a b ha hbs hne.symm
      (by omega) pb rest ih
    exact ⟨es,h⟩

theorem forced (s : Finset α) (d : α → Nat) (L : Nat)
    (total : ∑ i ∈ s, d i = 2*(L+1)) (strict : ∀ i ∈ s, d i < L+1)
    (a b : α) (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b)
    (pa : 0 < d a) (pb : 0 < d b) :
    ∃ es, Realized s d (L+1) es ∧ es.head? = some (a,b) :=
  step s d L total (fun i hi => (strict i hi).le) a b ha hb ne pa pb
    (fun i hi _ _ => Nat.le_of_lt_succ (strict i hi)) (pair s L)

#print axioms step
#print axioms pair
#print axioms forced
end Overfull.OddDeficits
