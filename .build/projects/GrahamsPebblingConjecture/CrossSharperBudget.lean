import CrossShortCycle

namespace Pebbling
open SimpleGraph Finset
variable {I : Type} [DecidableEq I] {H : SimpleGraph I}

theorem cycle_active_apart {c : Config I} {z b d a t : I}
    (zb : H.Adj z b) (zd : H.Adj z d) (ba : H.Adj b a) (da : H.Adj d a)
    (at' : H.Adj a t) (failure : ¬ Solvable H c t)
    (fuel : 4 ≤ c z) (cb : 1 ≤ c b) (cd : 1 ≤ c d) : b = d := by
  by_contra ne
  have sendB := (Produces.move zb).add (Produces.of_le (le_refl (pile b 1)))
  have sendD := (Produces.move zd).add (Produces.of_le (le_refl (pile d 1)))
  rw [fuel_join] at sendB sendD
  have arrivals := (sendB.trans (Produces.move ba)).add (sendD.trans (Produces.move da))
  rw [fuel_join] at arrivals
  refine failure ((Produces.of_le ?_).trans (arrivals.trans (Produces.move at')))
  intro i
  by_cases iz : i=z
  · subst i; simp [pile,zb.ne,zd.ne,fuel]
  by_cases ib : i=b
  · subst i; simp [pile,iz,ne,cb]
  by_cases id : i=d
  · subst i; simp [pile,iz,Ne.symm ne,cd]
  simp [pile,iz,ib,id]

theorem cycle_paid_sharper (n b e k low active heavy paid : ℕ)
    (wide : 9 ≤ b) (room : 36 ≤ n+2*b) (size : 68 ≤ n+4*b)
    (cap : n+2*e ≤ max (n-1+4*k) (7+8*k)) (limit : k ≤ 7)
    (split : low+active+1 = b)
    (four : 4 ≤ k → heavy = 0 ∧ b ≤ paid+2 ∧ 2*active ≤ b)
    (six : 6 ≤ k → active = 0)
    (spread : active+heavy ≤ paid+2) :
    e+heavy ≤ low+paid := by
  by_cases high : 6 ≤ k
  · obtain ⟨_,_,_⟩ := four (by omega)
    have := six high
    omega
  by_cases middle : 4 ≤ k
  · obtain ⟨_,_,_⟩ := four middle
    omega
  omega

end Pebbling
#print axioms Pebbling.cycle_active_apart
#print axioms Pebbling.cycle_paid_sharper
