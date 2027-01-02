import OddFour

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal : ℕ}

theorem support_credit (f : Row.Frame G r)
    (base : ∀ D : Config I, p ≤ ∑ i,D i → Produces H D (pile t goal))
    (C : Config (V × I)) (S : Finset I)
    (rich : ∀ i ∈ S, 5 ≤ amount C i ∧ ∃ B : Config V,
      B ≤ (fun x => C (x,i)) ∧ (∑ x,B x) = 4 ∧ ceilingMass B = 4)
    (size : 4*p+4*Fintype.card I ≤ (∑ z,C z)+2*S.card+3) :
    Produces (G □ H) C (pile (r,t) goal) := by
  let bonus (i : I) := if i ∈ S then 1 else 0
  let Q (i : I) := (amount C i+2*bonus i-1)/4
  have bound (i : I) : amount C i + 2*bonus i ≤ 4*Q i+4 := by
    unfold Q
    omega
  have count : (∑ i,bonus i) = S.card := by simp [bonus]
  have b := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,count,amount_total,
    sum_const,card_univ,smul_eq_mul] at b
  refine independent_fiber_packet_delivery C Q goal ?_ (base Q (by omega))
  intro i
  by_cases h : Q i = 0
  · apply Produces.of_le
    intro z
    simp [pile,h]
  by_cases good : i ∈ S
  · obtain ⟨large,B,sub,m,e⟩ := rich i good
    have eq : Q i = (amount C i+1)/4 := by simp [Q,bonus,good]
    by_cases big : 2 ≤ Q i
    · exact OddStock.reserve_many big f _ B sub m e
        (by change 4*Q i ≤ amount C i+1; omega)
    apply Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
    change 4*Q i < amount C i
    omega
  apply Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  change 4*Q i < amount C i
  simp only [Q,bonus,good,ite_false] at h ⊢
  omega

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.support_credit
