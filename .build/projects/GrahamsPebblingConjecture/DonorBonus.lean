import FinalNeighbor

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I]
  {G : SimpleGraph V} {r : V} {p : ℕ} {C : Config (V × I)} {t : I}

omit [DecidableEq I] [Fintype I] in
theorem expensive_solves (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (expensive : ∀ i, i ≠ t → p < layerCost C i) (i : I) (hi : i ≠ t) :
    Solvable G (fiberAt C i) r := by
  apply base
  exact (expensive i hi).le.trans (sum_le_sum fun x _ => by simp only [fiberAt]; omega)

omit [Fintype I] in
theorem expensive_finals (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (expensive : ∀ i, i ≠ t → p < layerCost C i)
    (bad : ¬ Solvable (withClique G I) C (r,t)) :
    ∃ z : I → V, ∀ i, i ≠ t → G.Adj (z i) r ∧
      Produces G (fiberAt C i) (pile (z i) 2) := by
  classical
  have one (i : I) : ∃ z, i ≠ t → G.Adj z r ∧ Produces G (fiberAt C i) (pile z 2) := by
    by_cases hi : i = t
    · exact ⟨r,fun ne => (ne hi).elim⟩
    have empty : fiberAt C i r = 0 := by
      by_contra! pos
      have stock : pile r 1 ≤ fiberAt C i := by
        intro x
        by_cases e : x = r <;> simp [pile,e]
        omega
      have split : pile r 1 + (fiberAt C i - pile r 1) = fiberAt C i := by
        ext x
        have h : pile r 1 x ≤ fiberAt C i x := stock x
        simp only [Pi.add_apply,Pi.sub_apply]
        omega
      have eq := congrArg (fun A : Config V => ∑ x, A x) split
      simp only [Pi.add_apply,sum_add_distrib] at eq
      have count : (∑ x, pile r 1 x) = 1 := by simp [pile]
      have large : p < ∑ x, fiberAt C i x :=
        (expensive i hi).trans_le (sum_le_sum fun x _ => by simp only [fiberAt]; omega)
      have route := (Produces.of_le (G := G) (le_refl (pile r 1))).add
        (base (fiberAt C i - pile r 1) (by omega))
      rw [split,unit_pair] at route
      exact bad (donor_two C r hi route)
    obtain ⟨z,h⟩ := final_neighbor empty (expensive_solves base expensive i hi)
    exact ⟨z,fun _ => h⟩
  exact Classical.skolem.mp one

theorem donor_bonus (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (expensive : ∀ i, i ≠ t → p < layerCost C i)
    (bad : ¬ Solvable (withClique G I) C (r,t)) (j : I) (hj : j ≠ t) :
    ∃ D : Config V, (∑ x, D x / 2) = layerPairs C j ∧
      (∑ x, (D x + 1) / 2) = layerCost C j + (Fintype.card I - 2) ∧
      ¬ Produces G D (pile r 2) := by
  classical
  obtain ⟨z,hz⟩ := expensive_finals base expensive bad
  let S := (univ.erase t).erase j
  have mem (i : I) : i ∈ S ↔ i ≠ j ∧ i ≠ t := by simp [S]
  have inj : Set.InjOn z S := by
    intro i hi l hl eq
    obtain ⟨e,a⟩ := hz i ((mem i).mp hi).2
    have b := (hz l ((mem l).mp hl).2).2
    rw [← eq] at b
    exact final_unique bad ((mem i).mp hi).2 ((mem l).mp hl).2 e a b
  let A := ∑ i ∈ S, pile (z i) 1
  have coord (x : V) : A x = if x ∈ S.image z then 1 else 0 := by
    have eq : A = ∑ v ∈ S.image z, pile v 1 := by rw [sum_image inj]
    rw [eq]
    simp [pile]
  have hole (x : V) (h : x ∈ S.image z) : C (x,j) = 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨ne,it⟩ := (mem i).mp hi
    exact final_hole bad it hj ne (hz i it).1 (hz i it).2
      (expensive_solves base expensive j hj)
  refine ⟨fiberAt C j + A,?_,?_,?_⟩
  · apply sum_congr rfl
    intro x _
    simp only [Pi.add_apply,fiberAt,coord]
    split <;> grind
  · have total : (∑ x, A x) = Fintype.card I - 2 := by
      have count : S.card = Fintype.card I - 2 := by
        unfold S
        rw [card_erase_of_mem (show j ∈ univ.erase t by simp [hj]), card_erase_of_mem (mem_univ t),card_univ]
        omega
      simp only [A,Finset.sum_apply]
      rw [sum_comm]
      simp [pile,count]
    rw [← total]
    unfold layerCost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [Pi.add_apply,fiberAt,coord]
    split <;> grind
  · intro pair
    have sent := Produces.sum S _ _ (fun i hi =>
      final_send ((mem i).mp hi).1 (hz i ((mem i).mp hi).2).2)
    have available : layer j (fiberAt C j) + ∑ i ∈ S, layer i (fiberAt C i) ≤ C := by
      intro ⟨x,l⟩
      by_cases e : l = j
      · subst l
        simp [layer,fiberAt,S]
      by_cases h : l ∈ S <;> simp [layer,fiberAt,h,e]
    have delivered : (∑ i ∈ S, pile (z i,j) 1) = layer j A := by
      ext ⟨x,l⟩
      by_cases e : l = j <;> simp [layer,A,pile,Prod.ext_iff,e]
    rw [delivered] at sent
    have start := (Produces.of_le available).trans
      ((Produces.of_le (le_refl (layer j (fiberAt C j)))).add sent)
    rw [← layer_add] at start
    have finish := pair.layer (⊤ : SimpleGraph I) j
    rw [layer_pile] at finish
    exact bad ((start.trans finish).trans
      (Produces.move (boxProd_adj_right.mpr ((top_adj j t).mpr hj))))

theorem quadratic_donor_pairs {d k : ℕ}
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (dense : DenseDouble G r k)
    (expensive : ∀ i, i ≠ t → Fintype.card V + d < layerCost C i)
    (bad : ¬ Solvable (withClique G I) C (r,t)) (j : I) (hj : j ≠ t) :
    k + d + (Fintype.card I - 2) + 1 ≤ layerPairs C j := by
  obtain ⟨D,pairs,cost,fail⟩ := donor_bonus base expensive bad j hj
  have e := expensive j hj
  have h := dense.critical (d + (Fintype.card I - 2)) D (by omega) fail
  omega

end Pebbling
#print axioms Pebbling.quadratic_donor_pairs
