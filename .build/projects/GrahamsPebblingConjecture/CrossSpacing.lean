import CrossLong
namespace Pebbling
open SimpleGraph Finset
variable {I : Type} [DecidableEq I] {H : SimpleGraph I}

theorem cycle_spacing {c : Config I} {z b d a t : I} (zd : H.Adj z d)
    (ba : H.Adj b a) (da : H.Adj d a) (at' : H.Adj a t) (zb : z ≠ b)
    (fail : ¬ Solvable H c t) (high : 2 ≤ c z) (heavy : 2 ≤ c b)
    (active : 1 ≤ c d) : b = d := by
  by_contra ne
  apply fail
  have step := (Produces.move zd).add (Produces.of_le (le_refl (pile d 1)))
  rw [fuel_join] at step
  have go := (step.trans (Produces.move da)).add (Produces.move ba)
  rw [fuel_join] at go
  refine (Produces.of_le ?_).trans (go.trans (Produces.move at'))
  intro i
  by_cases e : i=z
  · subst i; simp [pile,zd.ne,zb]; omega
  by_cases f : i=b
  · subst i; simp [pile,e,ne]; omega
  by_cases g : i=d
  · subst i; simp [pile,e,f]; omega
  simp [pile,e,f,g]

theorem cycle_paid (n b e k low active heavy paid : ℕ)
    (wide : 11 ≤ b) (room : 50 ≤ n+2*b)
    (cap : n+2*e ≤ max (n-1+4*k) (7+8*k)) (limit : k ≤ 7)
    (split : low+active+1 = b)
    (four : 4 ≤ k → heavy = 0 ∧ b ≤ paid+2)
    (six : 6 ≤ k → active = 0)
    (spread : active+heavy ≤ paid+2) :
    e+heavy ≤ low+paid := by
  by_cases top : 6 ≤ k
  · have := six top
    have := four (by omega)
    omega
  by_cases mid : 4 ≤ k
  · have := four mid
    omega
  omega

end Pebbling
#print axioms Pebbling.cycle_spacing
#print axioms Pebbling.cycle_paid
