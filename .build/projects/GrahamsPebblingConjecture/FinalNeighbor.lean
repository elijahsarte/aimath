import Assembly
import DonorCompression

namespace Pebbling
open SimpleGraph Finset
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}

theorem unit_pair (x : V) : pile x 1 + pile x 1 = pile x 2 := by
  ext y
  by_cases e : y = x <;> simp [pile,e]

theorem Assembly.used_pair {A : Config V} {x z : V} (tree : Assembly G x A)
    (ne : x ≠ z) (used : 0 < A z) : Produces G A (pile z 2) := by
  induction tree with
  | leaf v => simp [pile,Ne.symm ne] at used
  | @join u v A B edge left right ihA ihB =>
    by_cases eq : u = z
    · subst u
      rw [← unit_pair]
      exact left.sound.add right.sound
    simp only [Pi.add_apply] at used
    by_cases h : 0 < A z
    · exact (Produces.of_le (show A ≤ A+B from fun _ => Nat.le_add_right ..)).trans (ihA eq h)
    · exact (Produces.of_le (show B ≤ A+B from fun _ => Nat.le_add_left ..)).trans
        (ihB eq (by omega))

theorem final_neighbor {D : Config V} {r : V} (empty : D r = 0)
    (good : Solvable G D r) : ∃ z, G.Adj z r ∧ Produces G D (pile z 2) := by
  obtain ⟨A,le,t⟩ := assembly_iff_solvable.mpr good
  cases t with
  | leaf =>
    have h := le r
    simp [pile,empty] at h
  | @join u _ A B e a b =>
    refine ⟨u,e,?_⟩
    rw [← unit_pair]
    exact (Produces.of_le le).trans (a.sound.add b.sound)

theorem occupied_final_neighbor {D : Config V} {r z : V} (e : G.Adj z r)
    (good : Solvable G D r) (pos : 0 < D z) :
    Produces G D (pile z 2) ∨ Produces G (D + pile z 1) (pile r 2) := by
  obtain ⟨A,le,t⟩ := assembly_iff_solvable.mpr good
  by_cases used : 0 < A z
  · exact Or.inl ((Produces.of_le le).trans (t.used_pair e.ne.symm used))
  right
  have supply : A + pile z 2 ≤ D + pile z 1 := by
    intro x
    by_cases eq : x = z
    · subst x
      simp [pile]
      omega
    · simpa [pile,eq] using le x
  rw [← unit_pair]
  exact (Produces.of_le supply).trans (t.sound.add (Produces.move e))

abbrev fiberAt (C : Config (V × I)) (i : I) : Config V := fun x => C (x,i)

theorem final_send {C : Config (V × I)} {i t : I} {z : V} (ne : i ≠ t)
    (pair : Produces G (fiberAt C i) (pile z 2)) :
    Produces (withClique G I) (layer i (fiberAt C i)) (pile (z,t) 1) := by
  have h := pair.layer (⊤ : SimpleGraph I) i
  rw [layer_pile] at h
  exact h.trans (Produces.move (boxProd_adj_right.mpr ((top_adj i t).mpr ne)))

omit [DecidableEq V] in
theorem distinct_supply (C : Config (V × I)) {i j : I} (ne : i ≠ j) :
    layer i (fiberAt C i) + layer j (fiberAt C j) ≤ C := by
  intro ⟨x,l⟩
  by_cases e : l = i <;> by_cases h : l = j <;> simp [layer,fiberAt,e,h] <;> grind

theorem final_unique {C : Config (V × I)} {i j t : I} {z r : V}
    (bad : ¬ Solvable (withClique G I) C (r,t)) (hi : i ≠ t) (hj : j ≠ t)
    (edge : G.Adj z r) (a : Produces G (fiberAt C i) (pile z 2))
    (b : Produces G (fiberAt C j) (pile z 2)) : i = j := by
  by_contra ne
  have route := (final_send hi a).add (final_send hj b)
  rw [unit_pair] at route
  exact bad (((Produces.of_le (distinct_supply C ne)).trans route).trans
    (Produces.move (boxProd_adj_left.mpr edge)))

theorem final_hole {C : Config (V × I)} {i j t : I} {z r : V}
    (bad : ¬ Solvable (withClique G I) C (r,t)) (hi : i ≠ t) (hj : j ≠ t)
    (ne : i ≠ j) (edge : G.Adj z r) (a : Produces G (fiberAt C i) (pile z 2))
    (b : Solvable G (fiberAt C j) r) : C (z,j) = 0 := by
  by_contra! pos
  rcases occupied_final_neighbor edge b (Nat.pos_of_ne_zero pos) with pair|route
  · exact ne (final_unique bad hi hj edge a pair)
  have start := (Produces.of_le (G := withClique G I)
    (le_refl (layer j (fiberAt C j)))).add (final_send ne a)
  have finish := route.layer (⊤ : SimpleGraph I) j
  rw [layer_add,layer_pile,layer_pile] at finish
  exact bad ((((Produces.of_le (distinct_supply C ne.symm)).trans start).trans finish).trans
    (Produces.move (boxProd_adj_right.mpr ((top_adj j t).mpr hj))))

end Pebbling
#print axioms Pebbling.final_hole
