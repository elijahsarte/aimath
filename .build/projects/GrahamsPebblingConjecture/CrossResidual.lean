import CrossLocal
namespace Pebbling
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Config V} {t a b c z : V}

def CrossResidual (G : SimpleGraph V) (t : V) (D : Config V) :=
  ¬∃ A : Config V, A ≤ D ∧ 0 < (∑ x,A x) ∧ (∑ x,A x) ≤ 4 ∧ Solvable G A t

theorem CrossResidual.empty (h : CrossResidual G t D) : D t = 0 := by
  by_contra! pos
  refine h ⟨pile t 1,?_,by simp [pile],by simp [pile],Produces.of_le le_rfl⟩
  intro x
  by_cases e : x = t <;> simp [pile,e]; omega

theorem CrossResidual.near (h : CrossResidual G t D) (at' : G.Adj a t) :
    D a ≤ 1 := by
  by_contra! big
  refine h ⟨pile a 2,?_,by simp [pile],by simp [pile],Produces.move at'⟩
  intro x
  by_cases e : x = a <;> simp [pile,e]; omega

theorem CrossResidual.far (h : CrossResidual G t D) (ba : G.Adj b a) (at' : G.Adj a t) :
    D b ≤ 3 := by
  by_contra! big
  refine h ⟨pile b 4,?_,by simp [pile],by simp [pile],
    (Produces.pairs ba 2).trans (.move at')⟩
  intro x
  by_cases e : x = b <;> simp [pile,e]; omega

theorem CrossResidual.separate (h : CrossResidual G t D) (ba : G.Adj b a)
    (ca : G.Adj c a) (at' : G.Adj a t) (bc : b ≠ c) (db : 2 ≤ D b) (dc : 2 ≤ D c) :
    False := by
  have go := (Produces.move ba).add (.move ca)
  rw [fuel_join] at go
  refine h ⟨pile b 2 + pile c 2,?_,by simp [pile,sum_add_distrib],
    by simp [pile,sum_add_distrib],go.trans (.move at')⟩
  intro x
  by_cases e : x = b
  · subst x; simp [pile,bc]; omega
  by_cases g : x = c
  · subst x; simp [pile,bc.symm]; exact dc
  simp [pile,e,g]

theorem CrossResidual.vacant (h : CrossResidual G t D) (ba : G.Adj b a)
    (at' : G.Adj a t) (db : 2 ≤ D b) : D a = 0 := by
  by_contra! pos
  have go := (Produces.move ba).add (Produces.of_le (le_refl (pile a 1)))
  rw [fuel_join] at go
  refine h ⟨pile b 2 + pile a 1,?_,by simp [pile,sum_add_distrib],
    by simp [pile,sum_add_distrib],go.trans (.move at')⟩
  intro x
  by_cases e : x = b
  · subst x; simp [pile,ba.ne]
    exact db
  by_cases g : x = a
  · subst x; simp [pile,ba.ne.symm]; omega
  simp [pile,e,g]

theorem CrossResidual.activate (h : CrossResidual G t D) (zb : G.Adj z b)
    (ba : G.Adj b a) (at' : G.Adj a t) (dz : 2 ≤ D z) (db : 1 ≤ D b) : D a = 0 := by
  have za : z ≠ a := by
    intro eq
    subst z
    have := h.near at'
    omega
  by_contra! pos
  have go := (fuel_branch zb ba (i:=1) (j:=1) rfl).add (Produces.of_le (le_refl (pile a 1)))
  rw [fuel_join] at go
  refine h ⟨pile z 2 + pile b 1 + pile a 1,?_,by simp [pile,sum_add_distrib],
    by simp [pile,sum_add_distrib],go.trans (.move at')⟩
  intro x
  by_cases e : x = z
  · subst x; simp [pile,za,zb.ne]; exact dz
  by_cases g : x = b
  · subst x; simp [pile,e,ba.ne]; exact db
  by_cases f : x = a
  · subst x; simp [pile,za.symm,ba.ne.symm]; omega
  simp [pile,e,g,f]

end Pebbling
#print axioms Pebbling.CrossResidual.activate
#print axioms Pebbling.CrossResidual.separate
