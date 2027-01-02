import OddUnion
import OddSquare
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}

theorem branch_lift (X : Finset I) (out : t ∉ X)
    (solve : ∀ (S : Finset I) (_ : S = insert t X) (T : S), T.val = t →
      ∀ D : Config (V × S), Fintype.card S*p < ceilingMass D →
      Produces (G □ H.induce (S : Set I)) D (pile (r,T) 2)) :
    OddBranch G r p H t X := by
  intro C high
  let S := insert t X
  let T : S := ⟨t,mem_insert_self _ _⟩
  let f : (G □ H.induce (S : Set I)) →g (G □ H) := {
    toFun := fun z => (z.1,z.2.val)
    map_rel' := by
      rintro ⟨x,i⟩ ⟨y,j⟩ (e|e)
      · exact Or.inl ⟨e.1,congrArg Subtype.val e.2⟩
      exact Or.inr ⟨e.1,e.2⟩ }
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    change (x,i.val) = (y,j.val) at e
    exact Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2)
  have total : ceilingMass (C ∘ f) = ∑ i ∈ S, layerCost C i := by
    unfold ceilingMass
    rw [Fintype.sum_prod_type,sum_comm]
    exact Finset.sum_attach S (layerCost C)
  have hit := (solve S rfl T rfl (C ∘ f) (by
    rw [total,Fintype.card_coe]
    unfold S
    rwa [card_insert_of_notMem out,sum_insert out])).map f
  rw [push_pile] at hit
  refine (Produces.of_le ?_).trans hit
  intro z
  simp only [pushConfig,Finset.sum_apply,pile]
  by_cases hz : ∃ y, f y = z
  · obtain ⟨y,rfl⟩ := hz
    simp only [inj.eq_iff,sum_ite_eq,mem_univ,ite_true]
    exact le_rfl
  push Not at hz
  simp [Ne.symm (hz _)]

theorem square_branch (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    {u v z : I} (uv : u ≠ v) (zt : z ≠ t)
    (a : H.Adj t u) (b : H.Adj t v) (c : H.Adj u z) (d : H.Adj v z) :
    OddBranch G r p H t {u,v,z} := by
  apply branch_lift _ (by simp [a.ne,b.ne,zt.symm])
  intro S eq T ht
  subst S
  let U : (insert t {u,v,z} : Finset I) := ⟨u,by simp⟩
  let Y : (insert t {u,v,z} : Finset I) := ⟨v,by simp⟩
  let Z : (insert t {u,v,z} : Finset I) := ⟨z,by simp⟩
  apply square_odd base two T U Y Z (show H.Adj T.val u by rwa [ht])
    (show H.Adj T.val v by rwa [ht]) c d
  · intro i
    have h := i.property
    simp only [mem_insert,mem_singleton] at h
    simpa only [Subtype.ext_iff,U,Y,Z,ht] using h
  simp [a.ne,b.ne,zt.symm,uv,c.ne,d.ne]

end Pebbling
#print axioms Pebbling.branch_lift
#print axioms Pebbling.square_branch
