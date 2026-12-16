import CrossFamily
namespace Pebbling
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem CrossLayers.cover (f : CrossLayers G a b) (x : V) :
    x = a ∨ x = b ∨ x ∈ f.A ∨ x ∈ f.B := by
  have eq := f.split (fun v => if x = v then 1 else 0)
  simp at eq
  by_contra! bad
  simp [bad.1,bad.2.1,bad.2.2.1,bad.2.2.2] at eq

theorem CrossLayers.active (f : CrossLayers G a b)
    (cliqueA : ∀ u ∈ f.A, ∀ v ∈ f.A, u ≠ v → G.Adj u v)
    (cliqueB : ∀ u ∈ f.B, ∀ v ∈ f.B, u ≠ v → G.Adj u v)
    (t : V) (ht : t ∈ f.B) : RootCodegree G t 2 := by
  intro x ne far
  refine ⟨f.A.filter (G.Adj t),f.two t ht,?_⟩
  intro y hy
  obtain ⟨ya,ty⟩ := mem_filter.mp hy
  refine ⟨?_,ty.symm⟩
  rcases f.cover x with e|e|xa|xb
  · rw [e]; exact (f.near y ya).symm
  · exact (far (e.symm ▸ (f.far t ht))).elim
  · exact cliqueA x xa y ya (fun h => far (h.symm ▸ ty.symm))
  exact (far (cliqueB x xb t ht ne)).elim

theorem CrossLayers.cliques (f : CrossLayers G a b)
    (cliqueA : ∀ u ∈ f.A, ∀ v ∈ f.A, u ≠ v → G.Adj u v)
    (cliqueB : ∀ u ∈ f.B, ∀ v ∈ f.B, u ≠ v → G.Adj u v)
    (twoA : ∀ u ∈ f.A, 2 ≤ (f.B.filter (G.Adj u)).card) :
    CrossFamily G := by
  have wide : 2 ≤ f.A.card := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < f.B.card by have := f.wide; omega)
    exact (f.two u hu).trans (card_filter_le ..)
  let g : CrossLayers G b a := {
    A := f.B
    B := f.A
    split := fun w => by rw [f.split w]; omega
    wide := wide
    near := fun v hv => (f.far v hv).symm
    far := fun v hv => (f.near v hv).symm
    two := twoA
    back := by
      intro v hv
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (f.A.filter (G.Adj v)).card by
        have := f.two v hv; omega)
      exact ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2.symm⟩ }
  intro t
  rcases f.cover t with e|e|ta|tb
  · subst t; exact .inr ⟨b,⟨f⟩⟩
  · subst t; exact .inr ⟨a,⟨g⟩⟩
  · exact .inl (g.active cliqueB cliqueA t ta)
  exact .inl (f.active cliqueA cliqueB t tb)

end Pebbling
#print axioms Pebbling.CrossLayers.cliques
