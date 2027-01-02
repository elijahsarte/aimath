import PentagonLinear

namespace Pebbling
open Finset SimpleGraph
universe u

structure PentagonTower {I : Type u} [Fintype I] [DecidableEq I]
    (H : SimpleGraph I) (t : I) (n b j : ℕ) : Prop where
  order : Fintype.card I = 5^j*n
  bound : ∃ p : ℕ, p + 4^j*(4*n+1) = 4*Fintype.card I + 1 + 4^j*b ∧
    (∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t) ∧
    (∀ D : Config I, p < ceilingMass D → Produces H D (pile t 2))

variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p n b j : ℕ}

theorem Row.Frame.order (f : Row.Frame G r) : Fintype.card V = 5 := by
  rcases f with ⟨a,i,l,c,ia,atgt,il,lc,ct,it,ic,al,ac,lt,cover⟩
  have all : (univ : Finset V) = {i,l,a,c,r} := by
    ext x
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    have := cover x
    tauto
  rw [← card_univ, all]
  simp [il.ne,ia.ne,ic,it,al.symm,lc.ne,lt,ac,atgt.ne,ct.ne]

theorem PentagonTower.extend (f : Row.Frame G r)
    (ord : Fintype.card I = 5^j*n)
    (eq : p + 4^j*(4*n+1) = 4*Fintype.card I + 1 + 4^j*b)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t) :
    PentagonTower (G □ H) (r,t) n b (j+1) := by
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨t⟩
  constructor
  · rw [Fintype.card_prod,f.order,ord,pow_succ',mul_assoc]
  refine ⟨_,?_,pentagon_linear f base⟩
  rw [Fintype.card_prod,f.order,pow_succ',mul_assoc 4 (4^j),mul_assoc 4 (4^j)]
  omega

theorem PentagonTower.start (f : Row.Frame G r)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t) :
    PentagonTower (G □ H) (r,t) (Fintype.card I) p 1 :=
  PentagonTower.extend (j := 0) f (by simp) (by simp; omega) base

theorem PentagonTower.step (h : PentagonTower H t n b j) (f : Row.Frame G r) :
    PentagonTower (G □ H) (r,t) n b (j+1) := by
  obtain ⟨p,eq,base,_⟩ := h.bound
  exact PentagonTower.extend f h.order eq base

end Pebbling
#print axioms Pebbling.PentagonTower.start
#print axioms Pebbling.PentagonTower.step
