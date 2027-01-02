import OddClique

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {p : ℕ}

theorem square_odd (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (t u v z : I) (a : H.Adj t u) (b : H.Adj t v)
    (c : H.Adj u z) (d : H.Adj v z)
    (cover : ∀ i, i = t ∨ i = u ∨ i = v ∨ i = z)
    (order : Fintype.card I = 4)
    (C : Config (V × I)) (size : Fintype.card I * p < ceilingMass C) :
    Produces (G □ H) C (pile (r,t) 2) := by
  let h := fun x y : Bool => if x then (if y then z else u) else (if y then v else t)
  let f : withClique (withClique G Bool) Bool →g (G □ H) := {
    toFun := fun q => (q.1.1,h q.1.2 q.2)
    map_rel' := by
      rintro ⟨⟨w,x⟩,y⟩ ⟨⟨w',x'⟩,y'⟩ (e|e)
      · obtain ⟨e,rfl⟩ := e
        rcases e with e|e
        · obtain ⟨e,rfl⟩ := e
          exact Or.inl ⟨e,rfl⟩
        obtain ⟨e,rfl⟩ := e
        have ne := (top_adj x x').mp e
        apply Or.inr
        refine ⟨?_,rfl⟩
        cases x <;> cases x' <;> cases y <;> simp_all [h,a.symm,d.symm]
      obtain ⟨e,eq⟩ := e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have ne := (top_adj y y').mp e
      apply Or.inr
      refine ⟨?_,rfl⟩
      cases y <;> cases y' <;> cases x <;> simp_all [h,b.symm,c.symm] }
  have sur : Function.Surjective f := by
    rintro ⟨w,i⟩
    rcases cover i with rfl|rfl|rfl|rfl
    · exact ⟨((w,false),false),rfl⟩
    · exact ⟨((w,true),false),rfl⟩
    · exact ⟨((w,false),true),rfl⟩
    · exact ⟨((w,true),true),rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨sur,by simp [Fintype.card_prod,order,Nat.mul_assoc]⟩
  let D := C ∘ f
  have total : ceilingMass D = ceilingMass C := Equiv.sum_comp (Equiv.ofBijective f bij) (fun z => (C z+1)/2)
  have mass : Fintype.card Bool * (Fintype.card Bool * p) < ceilingMass D := by
    rw [total,Fintype.card_bool]
    rw [order] at size
    omega
  have one := fun B big => odd_clique_bound base two B false big
  have double := fun B big => odd_clique base two B false big
  have hit := (odd_clique one double D false mass).map f
  have eq : pushConfig f D = C := by
    ext y
    simp only [pushConfig,Finset.sum_apply]
    change (∑ x, pile (f x) (C (f x)) y) = C y
    rw [show (∑ x, pile (f x) (C (f x)) y) = ∑ z, pile z (C z) y from
      Equiv.sum_comp (Equiv.ofBijective f bij) (fun z => pile z (C z) y)]
    simp [pile]
  rw [eq,push_pile] at hit
  exact hit
end Pebbling
#print axioms Pebbling.square_odd
