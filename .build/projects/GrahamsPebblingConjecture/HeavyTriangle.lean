import CliqueSlack
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {p : ℕ} {i j t : I}

theorem pull_failure {J : Type} [Fintype J] [DecidableEq J] {K : SimpleGraph J}
    (f : K →g H) (inj : Function.Injective f) (C : Config (V × I)) (s : J)
    (bad : ¬ Solvable (G □ H) C (r,f s)) :
    ¬ Solvable (G □ K) (fun z => C (z.1,f z.2)) (r,s) := by
  let g : (G □ K) →g (G □ H) := {
    toFun := fun z => (z.1,f z.2)
    map_rel' := by
      rintro ⟨x,a⟩ ⟨y,b⟩ (h|h)
      · exact Or.inl ⟨h.1,congrArg f h.2⟩
      exact Or.inr ⟨f.map_rel h.1,h.2⟩ }
  have gi : Function.Injective g := by
    rintro ⟨x,a⟩ ⟨y,b⟩ e
    change (x,f a) = (y,f b) at e
    obtain ⟨h,k⟩ := Prod.mk.inj e
    exact Prod.ext h (inj k)
  intro win
  have route := win.map g
  rw [push_pile] at route
  apply bad
  refine (Produces.of_le ?_).trans route
  intro z
  simp only [pushConfig,Finset.sum_apply,pile]
  by_cases hz : ∃ y, g y = z
  · obtain ⟨y,rfl⟩ := hz
    simp only [gi.eq_iff, sum_ite_eq, mem_univ, ite_true]
    exact le_rfl
  push Not at hz
  simp [Ne.symm (hz _)]

theorem heavy_triangle
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (double : ∀ D : Config V, p+1 < ceilingMass D → Produces G D (pile r 2))
    (C : Config (V × I)) (bad : ¬ Solvable (G □ H) C (r,t))
    (it : H.Adj i t) (jt : H.Adj j t) (hi : p < layerCost C i) (hj : p < layerCost C j) :
    ¬ H.Adj i j := by
  intro ij
  let a : Fin 3 → I := fun k => if k = 0 then t else if k = 1 then i else j
  let f : (⊤ : SimpleGraph (Fin 3)) →g H := {
    toFun := a
    map_rel' := by
      intro x y e
      have ne := (top_adj x y).mp e
      fin_cases x <;> fin_cases y <;> first | exact it | exact jt | exact ij | exact it.symm | exact jt.symm | exact ij.symm | exact (ne rfl).elim }
  have inj : Function.Injective f := by
    intro x y e
    by_contra ne
    exact (f.map_rel ((top_adj x y).mpr ne)).ne e
  have fail := pull_failure f inj C 0 (r := r) bad
  let B : Config (V × Fin 3) := fun z => C (z.1,f z.2)
  have costly : ∀ k, k ≠ (0 : Fin 3) → p < layerCost B k := by
    intro k ne
    fin_cases k
    · exact (ne rfl).elim
    · exact hi
    exact hj
  obtain ⟨D,_,eq,no⟩ := donor_bonus base costly fail 1 (by decide)
  apply no
  apply double
  have h := costly 1 (by decide)
  rw [Fintype.card_fin] at eq
  unfold ceilingMass
  omega
end Pebbling
#print axioms Pebbling.pull_failure
#print axioms Pebbling.heavy_triangle
