import PentagonBoundary

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal : ℕ}

theorem pentagon_ceiling_boundary (f : Row.Frame G r)
    (neighbors : ∀ i, ∃ j, H.Adj i j) (pos : 3 ≤ p)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Produces H D (pile t goal))
    (C : Config (V × I)) (size : 2*p+4*Fintype.card I ≤ ceilingMass C+3) :
    Produces (G □ H) C (pile (r,t) goal) := by
  let D := fun i x => C (x,i)
  let m := fun i => ceilingMass (D i)
  let q := fun i => if m i ≤ 4 then 0 else (m i-2)/2
  have pay := Row.odd_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  have hit (i) : Produces G (D i) (pile r (q i)) := by
    by_cases h : m i ≤ 4
    · apply Produces.of_le
      intro x
      simp [pile,q,h]
    have route := pay (D i) (q i-1) (by
      change _ < m i
      simp [q,h]
      omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ q i by simp [q,h]; omega)] at route
  by_cases enough : p ≤ ∑ i, q i
  · exact independent_fiber_packet_delivery C q goal hit (base q enough)
  unfold ceilingMass at size
  rw [Fintype.sum_prod_type,sum_comm] at size
  change 2*p+4*Fintype.card I ≤ (∑ i,m i)+3 at size
  have upper (i) : m i ≤ 2*q i+4 ∧ (0 < q i → m i ≤ 2*q i+3) := by
    unfold q
    split <;> omega
  have sum : (∑ i, (2*q i+4)) = 2*(∑ i, q i)+4*Fintype.card I := by
    simp [sum_add_distrib,← mul_sum,Nat.mul_comm]
  have bound := sum_le_sum (s := univ) fun i _ => (upper i).1
  obtain ⟨i,active⟩ := active_credit q (by omega)
  have extra (j) : m j + pile i 1 j ≤ 2*q j+4 := by
    by_cases e : j = i
    · subst j
      simp [pile]
      have := (upper i).2 active
      omega
    simpa [pile,e] using (upper j).1
  have tight : (∑ j, (2*q j+4)) ≤ ∑ j, (m j + pile i 1 j) := by
    rw [sum,sum_add_distrib,show (∑ j, pile i 1 j) = 1 by simp [pile]]
    omega
  have full := exact_budget extra tight
  obtain ⟨j,edge⟩ := neighbors i
  have left : m i + 1 = 2*q i+4 := by simpa [pile] using full i
  have right : m j = 2*q j+4 := by simpa [pile,edge.ne.symm] using full j
  have zero : q j = 0 := by have := upper j; omega
  have single (z) (ne : z ≠ i) : q z = 0 := by
    have eq : m z = 2*q z+4 := by simpa [pile,ne] using full z
    have := upper z
    omega
  have uq : (∑ z, q z) = q i := sum_eq_single i (fun z _ => single z) (by simp)
  have tall : 2 ≤ q i := by omega
  have low (z) : m z ≤ ∑ x, D z x :=
    sum_le_sum fun x _ => by omega
  obtain ⟨x,pair⟩ := frame_pair f (D i) (by have := low i; omega)
  refine upgrade_row C q goal hit (fun B h => base B (by omega)) edge x pair ?_ ?_
  · have mass := (remove_pair_mass (D i) x pair).2
    change _+1 = m i at mass
    have move := pay (D i-pile x 2) (q i-1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q i)] at move
  rw [zero]
  apply Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  change _ < ∑ v, (D j+pile x 1) v
  simp only [Pi.add_apply,sum_add_distrib]
  rw [show (∑ v, pile x 1 v) = 1 by simp [pile]]
  have := low j
  omega

theorem pentagon_partner_step (f : Row.Frame G r)
    (neighbors : ∀ i, ∃ j, H.Adj i j)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (ratio : 4*Fintype.card I ≤ p+4) :
    (∀ C : Config (V × I), 5*p ≤ ∑ z, C z → Solvable (G □ H) C (r,t)) ∧
    (∀ C : Config (V × I), 5*p < ceilingMass C → Produces (G □ H) C (pile (r,t) 2)) := by
  by_cases high : 4*Fintype.card I ≤ p+3
  · exact pentagon_large_partner f base high
  have nonempty : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨t⟩
  have ord := order_le_rooted_sufficient t base
  constructor
  · intro C h
    exact pentagon_boundary f neighbors (by omega : 2 ≤ p) base C (by omega)
  intro C h
  exact pentagon_ceiling_boundary f neighbors (by omega : 3 ≤ 2*p)
    (double_at_twice base) C (by omega)

end Pebbling
#print axioms Pebbling.pentagon_ceiling_boundary
#print axioms Pebbling.pentagon_partner_step
