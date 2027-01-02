import GatewayCover

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem ear_transfer {a i j : I} {q : ℕ}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (S : Finset I) (cut : Sᶜ = {i,a}) (ht : t ∈ S) (hj : j ∈ S)
    (core : ∀ D : Config (V × S), q ≤ ∑ x, D x →
      Solvable (G □ H.induce (S : Set I)) D (r,⟨t,ht⟩))
    (C : Config (V × I)) (size : q + 2*p ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  classical
  by_contra fail
  let T : S := ⟨t,ht⟩
  let g : I → S := fun x => if x = i then ⟨j,hj⟩ else T
  have reach (x) (h : x ∉ S) : H.Adj x (g x).val := by
    have hx := mem_compl.mpr h
    rw [cut,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · simpa [g] using ij
    simpa [g,ia.ne.symm,T] using atgt
  have high := omitted_layer_cost_of_unsolved G H S g r T C _ _ size reach core fail
  rw [cut,sum_pair ia.ne] at high
  exact (not_le_of_gt high) (gateway_charge base two C fail ia atgt)

theorem pentagon_bound {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) (size : 6*p ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  classical
  let S : Finset I := {t,j,b}
  have cut : Sᶜ = {i,a} := by
    ext x
    rcases cover x with rfl|rfl|rfl|rfl|rfl <;>
      simp [S,it,it.symm,ib,ib.symm,aj,aj.symm,ab,ab.symm,atgt.ne,atgt.ne.symm,ij.ne,ij.ne.symm]
  have ht : t ∈ S := by simp [S]
  have hj : j ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  apply ear_transfer (q := 4*p) base two ia atgt ij S cut ht hj _ C (by omega)
  intro D big
  let T : S := ⟨t,ht⟩
  let J : S := ⟨j,hj⟩
  let B : S := ⟨b,hb⟩
  by_cases near : H.Adj j t
  · have center (x : S) (ne : x ≠ T) : (H.induce (S : Set I)).Adj x T := by
      have h := x.property
      simp only [S,mem_insert,mem_singleton] at h
      rcases h with e|e|e
      · exact (ne (Subtype.ext e)).elim
      · change H.Adj x.val t; rwa [e]
      change H.Adj x.val t; rwa [e]
    apply centered_product_sufficient G _ r T p center base two D
    have h : S.card ≤ 3 := by unfold S; exact (card_insert_le _ _).trans (by have := card_insert_le j ({b} : Finset I); simp at this; omega)
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_right p (show S.card ≤ 4 by omega)).trans big
  apply gateway_cover_product base two {J} (fun _ => B) _ _ _ _ D
  · simp only [Fintype.card_coe,image_singleton,card_singleton]
    have h : S.card = 3 := by simp [S,jt.symm,bt.ne.symm,jb.ne]
    rw [h]; exact big
  · exact fun e => jt (congrArg Subtype.val (mem_singleton.mp e).symm)
  · intro x hx; rw [mem_singleton.mp hx]; exact near
  · intro x hx; rw [mem_singleton.mp hx]; exact ⟨jb,bt⟩
  intro x nx ne no
  have h := x.property
  simp only [S,mem_insert,mem_singleton] at h
  rcases h with e|e|e
  · exact (ne (Subtype.ext e)).elim
  · exact (nx (mem_singleton.mpr (Subtype.ext e))).elim
  exact (no (show H.Adj x.val t by rwa [e])).elim

end Pebbling
#print axioms Pebbling.ear_transfer
#print axioms Pebbling.pentagon_bound
