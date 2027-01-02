import TwoLongOne
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r i j a x y : V} {C : Config V}

theorem final_fork_payment (no : ¬ Produces G C (pile a 2))
    (pairs : pile i 2 + pile j 2 ≤ C) (di : Deep G r i) (dj : Deep G r j)
    (ne : x ≠ y) (cx : 0 < C x) (cy : 0 < C y)
    (u : G.Adj i x) (v : G.Adj j y) (w : G.Adj x a) (z : G.Adj y a)
    (edge : G.Adj a r) : False := by
  have available := two_supplies pairs ne cx cy u.ne
    (fun eq => di.2.2 a (eq.symm ▸ z) edge) (fun eq => dj.2.2 a (eq.symm ▸ w) edge) v.ne
  have first := (relay u w).add (relay v z)
  rw [RootTree.join_pile] at first
  exact no ((Produces.of_le available).trans first)

theorem final_gateway_zero (no : ¬ Produces G C (pile a 2))
    (hi : 2 ≤ C i) (deep : Deep G r i)
    (cx : 0 < C x) (u : G.Adj i x) (w : LastTwo G r x a) : C a = 0 := by
  by_contra! h
  have sub : pile i 2 ≤ C := by
    intro z
    by_cases e : z = i <;> simp [pile,e,hi]
  have ai : a ≠ i := fun eq => deep.2.1 (eq ▸ w.2.1)
  have fit := add_spare (add_spare sub (by simp [pile,u.ne.symm]) cx)
    (by simp [pile,ai,w.1.ne.symm]) (show 0 < C a by omega)
  have first := (relay u w.1).add (Produces.of_le (le_refl (pile a 1)))
  rw [RootTree.join_pile] at first
  exact no ((Produces.of_le fit).trans first)

theorem final_triple_cap [Fintype V] (no : ¬ Produces G C (pile a 2))
    (cx : 0 < C x) (w : LastTwo G r x a)
    (S : Finset V) (reach : ∀ i ∈ S, G.Adj i x) :
    (∑ i ∈ S,C i/2) ≤ 2 := by
  by_contra! high
  let A (i : V) := if i ∈ S then C i/2 else 0
  have supply : 3 ≤ ∑ i,A i := by simpa [A,← sum_filter] using (show 3 ≤ ∑ i ∈ S,C i/2 by omega)
  obtain ⟨Q,sub,count⟩ := subconfig_of_size A 3 supply
  let B := ∑ i,pile i (2*Q i)
  have point (z : V) : B z = 2*Q z := by simp [B,pile]
  have small : B ≤ C := by
    intro z
    have h : Q z ≤ A z := sub z
    change B z ≤ C z
    rw [point]
    unfold A at h
    split at h <;> omega
  have absent : x ∉ S := fun h => (reach x h).ne rfl
  have empty : B x = 0 := by
    have h : Q x ≤ A x := sub x
    simp [A,absent] at h
    simp [point,h]
  have win : Produces G B (∑ i,pile x (Q i)) := by
    apply Produces.sum
    intro i _
    by_cases hi : i ∈ S
    · exact Produces.pairs (reach i hi) _
    have h : Q i ≤ A i := sub i
    simp [A,hi] at h
    apply Produces.of_le
    intro z
    simp [pile,h]
  have eq : (∑ i,pile x (Q i)) = pile x 3 := by
    ext z
    by_cases e : z = x <;> simp [pile,e,count]
  rw [eq] at win
  have step := win.add (Produces.of_le (le_refl (pile x 1)))
  rw [RootTree.join_pile] at step
  exact no ((Produces.of_le (add_spare small empty cx)).trans (step.trans (Produces.pairs w.1 2)))

theorem final_cap [Fintype V] {p : ℕ} (h : LongFailure G r p C) (no : ¬ Produces G C (pile a 2))
    (S : Finset V) (paths : ∀ i ∈ S, 2 ≤ C i ∧ LongWay G r i a) :
    (∑ i ∈ S,C i/2) ≤ 2 := by
  by_cases b : S.Nonempty
  · obtain ⟨i,hi⟩ := b
    obtain ⟨ci,x,u,w⟩ := paths i hi
    apply final_triple_cap no (h.live i ci x u) w
    intro j hj
    by_cases same : i = j
    · exact same ▸ u
    obtain ⟨cj,y,v,z⟩ := paths j hj
    by_cases eq : x = y
    · exact eq.symm ▸ v
    exfalso
    apply final_fork_payment no _ (h.deep ci) (h.deep cj) eq
      (h.live i ci x u) (h.live j cj y v) u v w.1 z.1 w.2.1
    intro k
    by_cases id : k = i
    · subst k; simp [pile,same,ci]
    by_cases jd : k = j
    · subst k; simp [pile,Ne.symm same,cj]
    simp [pile,id,jd]
  simp [not_nonempty_iff_eq_empty.mp b]

end Pebbling
#print axioms Pebbling.final_cap
