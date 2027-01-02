import CascadeMatching

namespace Pebbling.Row
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I}

def supported (G : SimpleGraph V) (S : Finset V) :=
  ∀ i ∈ S, ∃ j ∈ S, G.Adj i j

theorem delete_step {S : Finset V} (pos : S.Nonempty) (ok : supported G S) :
    ∃ i ∈ S, ∃ j ∈ S, G.Adj i j ∧
      (supported G (S.erase i) ∨ supported G ((S.erase i).erase j)) := by
  obtain ⟨v,hv⟩ := pos
  by_cases good : supported G (S.erase v)
  · obtain ⟨j,hj,h⟩ := ok v hv
    exact ⟨v,hv,j,hj,h,Or.inl good⟩
  unfold supported at good
  push Not at good
  obtain ⟨i,hi,alone⟩ := good
  obtain ⟨ne,inside⟩ := mem_erase.mp hi
  have leaf (k) (hk : k ∈ S) (edge : G.Adj i k) : k = v := by
    by_contra n
    exact alone k (mem_erase.mpr ⟨n,hk⟩) edge
  have edge : G.Adj i v := by
    obtain ⟨k,hk,e⟩ := ok i inside
    rwa [← leaf k hk e]
  refine ⟨i,inside,v,hv,edge,?_⟩
  by_cases other : ∃ w ∈ S.erase i, G.Adj v w
  · left
    intro z hz
    obtain ⟨k,hk,e⟩ := ok z (mem_erase.mp hz).2
    by_cases h : k = i
    · subst k
      rwa [leaf z (mem_erase.mp hz).2 e.symm]
    exact ⟨k,mem_erase.mpr ⟨h,hk⟩,e⟩
  right
  intro z hz
  obtain ⟨nv,hz'⟩ := mem_erase.mp hz
  obtain ⟨k,hk,e⟩ := ok z (mem_erase.mp hz').2
  have ni : k ≠ i := by
    rintro rfl
    exact nv (leaf z (mem_erase.mp hz').2 e.symm)
  have nk : k ≠ v := by
    rintro rfl
    exact other ⟨z,hz',e.symm⟩
  exact ⟨k,mem_erase.mpr ⟨nk,mem_erase.mpr ⟨ni,hk⟩⟩,e⟩

namespace Frame
variable (f : Frame H t)

theorem donate (C : Config I) {i j : V} (edge : G.Adj i j) :
    ∃ (k : ℕ) (R : Config I),
      Produces (H □ G) (layer i C) (pile (t,i) k + layer j R) ∧
      2*f.weight C+f.near R ≤ 8*k+6+f.near C+2*f.weight R := by
  by_cases small : 2*f.weight C ≤ 8*(C t+f.quota C)+6+f.near C
  · have h := (f.regular C).layer G i
    rw [layer_pile] at h
    have zero : layer j (0 : Config I) = 0 := by ext x; simp [layer]
    exact ⟨_,0,by rw [zero,add_zero]; exact h,by simpa [weight,near,off] using small⟩
  have b := f.bounds C
  unfold weight at small
  have pair : ∃ z, (z = f.i ∨ z = f.j) ∧ 2 ≤ C z := by
    unfold near off at *
    by_cases h : 2 ≤ C f.i
    · exact ⟨_,Or.inl rfl,h⟩
    exact ⟨_,Or.inr rfl,by omega⟩
  obtain ⟨z,hz,large⟩ := pair
  have away : z ≠ t := by rcases hz with rfl|rfl; exact f.it; exact f.jt
  have h := (f.donor C (by omega) z away large).layer G i
  rw [layer_add,layer_pile,layer_pile] at h
  have step : (H □ G).Adj (z,i) (z,j) := boxProd_adj_right.mpr edge
  have a := h.trans ((Produces.of_le le_rfl).add (Produces.move step))
  refine ⟨_,pile z 1,by rw [layer_pile]; exact a,?_⟩
  have n : f.near (pile z 1) = 0 := by
    rcases hz with rfl|rfl
    · simp [near,pile,f.ia.ne.symm,f.ib.symm]
    simp [near,pile,f.aj,f.jb.ne.symm]
  unfold weight
  rw [n,f.delta z away]
  omega

end Frame
end Pebbling.Row
