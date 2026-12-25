import PentagonTower
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p d : ℕ}

omit [DecidableEq V] [Fintype V] in
theorem Row.Frame.neighbors (f : Row.Frame G r) (x : V) :
    ∃ u v, G.Adj x u ∧ G.Adj x v ∧ u ≠ v := by
  rcases f.cover x with e|e|e|e|e <;> rw [e]
  · exact ⟨_,_,f.atgt.symm,f.bt.symm,f.ab⟩
  · exact ⟨_,_,f.ia.symm,f.atgt,f.it⟩
  · exact ⟨_,_,f.ia,f.ij,f.aj⟩
  · exact ⟨_,_,f.ij.symm,f.jb,f.ib⟩
  · exact ⟨_,_,f.jb.symm,f.bt,f.jt⟩

theorem pentagon_growth [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (x : V × I) : d+2 ≤ (univ.filter ((G □ H).Adj x)).card := by
  obtain ⟨u,v,hu,hv,ne⟩ := f.neighbors x.1
  let S := (univ.filter (H.Adj x.2)).image (Prod.mk x.1)
  have card : S.card = (univ.filter (H.Adj x.2)).card :=
    card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)
  have sub : insert (u,x.2) (insert (v,x.2) S) ⊆ univ.filter ((G □ H).Adj x) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hz with e|hz
    · rw [e]; exact boxProd_adj_left.mpr hu
    rcases mem_insert.mp hz with e|hz
    · rw [e]; exact boxProd_adj_left.mpr hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact boxProd_adj_right.mpr (mem_filter.mp hw).2
  have h := card_le_card sub
  rw [card_insert_of_notMem (by simp [S,ne,hu.ne]),
      card_insert_of_notMem (by simp [S,hv.ne]),card] at h
  exact (Nat.add_le_add_right (degree x.2) 2).trans h
end Pebbling
#print axioms Pebbling.pentagon_growth
