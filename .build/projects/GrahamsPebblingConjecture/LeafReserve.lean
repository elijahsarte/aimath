import GatewayCover

namespace Pebbling
open Finset SimpleGraph
variable {I : Type*} [Fintype I] [DecidableEq I] {H : SimpleGraph I} {t : I}

theorem leaf_reserve (A : Finset I) (g : I → I) (ht : t ∉ A)
    (far : ∀ i ∈ A, ¬ H.Adj i t)
    (via : ∀ i ∈ A, H.Adj i (g i) ∧ H.Adj (g i) t)
    (leaf : ∀ i ∈ A, ∀ j, H.Adj i j → j = g i)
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
  let P (D : Config I) := D t = 0 ∧ (∀ i ∉ A, D i ≤ 1) ∧
    ∀ i ∈ A, D i + 2*D (g i) ≤ 3
  have start : P C := by
    refine ⟨by simp [C,B,ht],?_,?_⟩
    · intro i hi
      simp [C,hi]; split <;> omega
    intro i hi
    have h : g i ∈ B := mem_insert_of_mem (mem_image_of_mem g hi)
    simp [C,hi,dis i hi,h,out i hi]
  have step {D E} (s : Step H D E) (h : P D) : P E := by
    cases s with
    | @move R v w e =>
      obtain ⟨zero,low,pair⟩ := h
      have hv : v ∈ A := by
        by_contra no
        have := low v no
        simp [pile] at this
      have eq := leaf v hv w e
      subst w
      have bound := pair v hv
      have nv := e.ne
      simp [pile,nv.symm] at bound
      refine ⟨?_,?_,?_⟩
      · simp [pile,Ne.symm (via v hv).2.ne] at zero ⊢
        exact zero.1
      · intro i hi
        specialize low i hi
        by_cases h : i = g v
        · subst i; simp [pile]; omega
        simp [pile,h] at low ⊢
        split at low <;> omega
      intro i hi
      specialize pair i hi
      by_cases h : i = v
      · subst i; simp [pile,nv]; omega
      have ne : g i ≠ g v := fun eq => h (inj hi hv eq)
      have ig : i ≠ g v := fun eq => out v hv (eq ▸ hi)
      have gv : g i ≠ v := fun eq => out i hi (eq.symm ▸ hv)
      simpa [pile,ne,ig,gv,h] using pair
  by_contra! small
  obtain ⟨R,moves⟩ := suff C (by omega) t
  have inv {D} (m : Moves H C D) : P D := by
    induction m with
    | refl => exact start
    | tail _ s ih => exact step s ih
  have := (inv moves).1
  simp [pile] at this

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {p : ℕ}

theorem leaf_cover_graham
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (F A : Finset I) (g : I → I) (outside : t ∉ F)
    (far : ∀ i ∈ F, ¬ H.Adj i t)
    (via : ∀ i ∈ F, H.Adj i (g i) ∧ H.Adj (g i) t)
    (rest : ∀ i ∉ F, i ≠ t → ¬ H.Adj i t →
      ∃ a b, a ≠ b ∧ H.Adj t a ∧ H.Adj t b ∧ H.Adj a i ∧ H.Adj b i)
    (sub : A ⊆ F) (cover : A.image g = F.image g)
    (leaf : ∀ i ∈ A, ∀ j, H.Adj i j → j = g i)
    (inj : Set.InjOn g A) {q : ℕ} (suff : Sufficient H q)
    (C : Config (V × I)) (size : p*q ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  have lower := leaf_reserve A g (fun h => outside (sub h))
    (fun i h => far i (sub h)) (fun i h => via i (sub h)) leaf inj suff
  apply gateway_cover_product base two F g outside far via rest C
  rw [← cover,card_image_of_injOn inj,Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ lower).trans size

end Pebbling
#print axioms Pebbling.leaf_reserve
#print axioms Pebbling.leaf_cover_graham
