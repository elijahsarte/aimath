import GatewayCover

namespace Pebbling
open Finset SimpleGraph
variable {I : Type*} [Fintype I] [DecidableEq I] {H : SimpleGraph I} {t : I}

theorem exit_reserve (F A : Finset I) (g : I → I) (ht : t ∉ A)
    (far : ∀ i ∈ A, ¬ H.Adj i t)
    (via : ∀ i ∈ A, H.Adj i (g i) ∧ H.Adj (g i) t)
    (sub : A ⊆ F) (outside : t ∉ F)
    (close : ∀ i ∈ F, ∀ j, H.Adj i j → j = g i ∨ (j ∈ F ∧ g j = g i))
    (near : ∀ i ∈ F, H.Adj (g i) t) (external : ∀ i ∈ F, g i ∉ F)
    (inj : Set.InjOn g A) {q : ℕ} (suff : Sufficient H q) :
    Fintype.card I + A.card ≤ q := by
  classical
  let B := insert t (A.image g)
  have out (i) (hi : i ∈ A) : g i ∉ A := fun h => far _ h (via i hi).2
  have dis (i) (hi : i ∈ A) : i ∉ B := by
    unfold B; rw [mem_insert]
    rintro (rfl|h)
    · exact ht hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact out j hj hi
  have nt : t ∉ A.image g := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact (via i hi).2.ne e
  let C : Config I := fun i => (if i ∈ B then 0 else 1) + (if i ∈ A then 2 else 0)
  have count : (∑ i, C i) + B.card = Fintype.card I + A.card*2 := by
    have h : (∑ i, if i ∈ B then 0 else 1 : ℕ) + B.card = Fintype.card I := by
      have eq : (fun i => if i ∈ B then 0 else 1 : I → ℕ) = fun i => if i ∈ Bᶜ then 1 else 0 := by ext i; simp
      rw [eq,← sum_filter,show univ.filter (fun i => i ∈ Bᶜ) = Bᶜ by ext; simp,sum_const,smul_eq_mul,mul_one,card_compl_add_card]
    simp only [C,sum_add_distrib]
    have z : (∑ i, if i ∈ A then 2 else 0 : ℕ) = A.card*2 := by
      rw [← sum_filter]; simp
    rw [z]
    omega
  have card : B.card = A.card+1 := by
    simp [B,nt,card_image_of_injOn inj]
  let P (D : Config I) := D t = 0 ∧ ∀ i, 2 ≤ D i →
    i ∈ F ∧ D i ≤ 3 ∧ D (g i) = 0 ∧ ∀ j, g j = g i → 2 ≤ D j → j = i
  have active (i) (hi : 2 ≤ C i) : i ∈ A := by
    by_contra no
    simp [C,no] at hi
    split at hi <;> omega
  have start : P C := by
    refine ⟨by simp [C,B,ht],?_⟩
    intro i h
    have hi := active i h
    have hb : g i ∈ B := mem_insert_of_mem (mem_image_of_mem g hi)
    exact ⟨sub hi,by simp [C,hi,dis i hi],by simp [C,hb,out i hi],
      fun j e hj => inj (active j hj) hi e⟩
  have step {D E} (s : Step H D E) (h : P D) : P E := by
    cases s with
    | @move R v w edge =>
      obtain ⟨zero,old⟩ := h
      obtain ⟨hv,cap,empty,only⟩ := old v (by simp [pile])
      have nw := edge.ne
      have bound : R v ≤ 1 := by simp [pile] at cap; omega
      have low (j) (eq : g j = g v) : R j ≤ 1 := by
        by_contra! high
        have same := only j eq (by simp [pile]; omega)
        subst j
        omega
      have free : R (g v) = 0 := by simp [pile] at empty; exact empty.1
      have kind := close v hv w edge
      have wt : w ≠ t := by
        rcases kind with e|⟨hw,_⟩
        · exact e.symm ▸ (near v hv).ne
        exact fun e => outside (e ▸ hw)
      refine ⟨by simp [pile,Ne.symm wt]; simp [pile] at zero; exact zero.1,?_⟩
      intro i hi
      by_cases iw : i = w
      · subst i
        simp [pile] at hi
        rcases kind with e|⟨hw,eq⟩
        · rw [e,free] at hi; omega
        have wn : w ≠ g w := by
          intro e
          rw [e,eq,free] at hi
          omega
        refine ⟨hw,?_,?_,?_⟩
        · have := low w eq; simp [pile]; omega
        · simp [pile,eq,free,show g v ≠ w from eq ▸ wn.symm]
        intro j same hj
        by_contra no
        have := low j (same.trans eq)
        simp [pile,no] at hj
        omega
      simp [pile,iw] at hi
      obtain ⟨fi,ci,gi,unique⟩ := old i (by simp [pile]; omega)
      have diff : g i ≠ g v := fun e => by have := low i e; omega
      have miss : w ≠ g i := by
        rcases kind with e|⟨hw,eq⟩
        · exact fun z => diff (z.symm.trans e)
        intro z
        -- exits lie outside the territory
        exact external i fi (z ▸ hw)
      refine ⟨fi,?_,?_,?_⟩
      · simp [pile,iw]; simp [pile] at ci; omega
      · simp [pile,miss.symm]; simp [pile] at gi; exact gi.1
      intro j same hj
      by_cases jw : j = w
      · subst j
        rcases kind with e|⟨_,eq⟩
        · simp [pile] at hj; rw [e,free] at hj; omega
        exact (diff (same.symm.trans eq)).elim
      simp [pile,jw] at hj
      exact unique j same (by simp [pile]; omega)
  by_contra! small
  obtain ⟨R,moves⟩ := suff C (by omega) t
  have inv {D} (m : Moves H C D) : P D := by
    induction m with
    | refl => exact start
    | tail _ s ih => exact step s ih
  have := (inv moves).1
  simp [pile] at this

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {p : ℕ}

theorem exit_cover_graham
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (F A : Finset I) (g : I → I) (outside : t ∉ F)
    (far : ∀ i ∈ F, ¬ H.Adj i t)
    (via : ∀ i ∈ F, H.Adj i (g i) ∧ H.Adj (g i) t)
    (rest : ∀ i ∉ F, i ≠ t → ¬ H.Adj i t →
      ∃ a b, a ≠ b ∧ H.Adj t a ∧ H.Adj t b ∧ H.Adj a i ∧ H.Adj b i)
    (sub : A ⊆ F) (cover : A.image g = F.image g)
    (close : ∀ i ∈ F, ∀ j, H.Adj i j → j = g i ∨ (j ∈ F ∧ g j = g i))
    (inj : Set.InjOn g A) {q : ℕ} (suff : Sufficient H q)
    (C : Config (V × I)) (size : p*q ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  have lower := exit_reserve F A g (fun h => outside (sub h))
    (fun i h => far i (sub h)) (fun i h => via i (sub h))
    sub outside close (fun i h => (via i h).2) (fun i h u => far _ u (via i h).2) inj suff
  apply gateway_cover_product base two F g outside far via rest C
  rw [← cover,card_image_of_injOn inj,Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ lower).trans size

end Pebbling
#print axioms Pebbling.exit_reserve
#print axioms Pebbling.exit_cover_graham
