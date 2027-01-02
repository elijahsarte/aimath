import RowUpgrade

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal : ℕ}

theorem pentagon_boundary (f : Row.Frame G r)
    (neighbors : ∀ i, ∃ j, H.Adj i j) (pos : 2 ≤ p)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Produces H D (pile t goal))
    (C : Config (V × I)) (size : 4*p+4*Fintype.card I ≤ (∑ z, C z)+4) :
    Produces (G □ H) C (pile (r,t) goal) := by
  let D := fun i x => C (x,i)
  let m := fun i => ∑ x, D i x
  let q := fun i => (m i-1)/4
  have pay := Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  have hit (i) : Produces G (D i) (pile r (q i)) := by
    by_cases h : q i = 0
    · apply Produces.of_le
      intro x
      simp [pile,h]
    apply pay
    change 4*q i < m i
    unfold q at *
    omega
  by_cases enough : p ≤ ∑ i, q i
  · exact independent_fiber_packet_delivery C q goal hit (base q enough)
  rw [Fintype.sum_prod_type,sum_comm] at size
  change 4*p+4*Fintype.card I ≤ (∑ i,m i)+4 at size
  have upper (i) : m i ≤ 4*q i+4 := by unfold q; omega
  have sum : (∑ i, (4*q i+4)) = 4*(∑ i, q i)+4*Fintype.card I := by
    simp [sum_add_distrib,← mul_sum,Nat.mul_comm]
  have bound := sum_le_sum (s := univ) fun i _ => upper i
  have full := exact_budget upper (by omega)
  obtain ⟨i,active⟩ := active_credit q (by omega)
  obtain ⟨j,edge⟩ := neighbors i
  obtain ⟨x,pair⟩ := frame_pair f (D i) (by change 5 < m i; have := full i; omega)
  refine upgrade_row C q goal hit (fun B h => base B (by omega)) edge x pair ?_ ?_
  · apply pay
    have mass := (remove_pair_mass (D i) x pair).1
    change _ + 2 = m i at mass
    change 4*q i < ∑ v, (D i-pile x 2) v
    have := full i
    omega
  apply pay
  change 4*(q j+1) < ∑ v, (D j+pile x 1) v
  simp only [Pi.add_apply,sum_add_distrib]
  rw [show (∑ v, pile x 1 v) = 1 by simp [pile]]
  change _ < m j + 1
  have := full j
  omega

end Pebbling
#print axioms Pebbling.pentagon_boundary
