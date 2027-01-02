import LinearPartner
import PentagonDemand
import RowFrame

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem ceiling_partner_demand (C : Config (V × I)) (c b threshold goal : ℕ)
    (pos : 1 ≤ c)
    (route : ∀ (k : ℕ) (D : Config V), c*k+b < ceilingMass D →
      Produces G D (pile r (k+1)))
    (base : ∀ D : Config I, threshold ≤ ∑ i, D i → Produces H D (pile t goal))
    (mass : c*(threshold-1)+b*Fintype.card I < ceilingMass C) :
    Produces (G □ H) C (pile (r,t) goal) := by
  have chooseCredit (D : Config V) : ∃ k, Produces G D (pile r k) ∧
      ceilingMass D ≤ c*k+b := by
    let n := ceilingMass D
    let k := (n+c-1-b)/c
    have mod := Nat.mod_lt (n+c-1-b) pos
    have div : (n+c-1-b)%c+c*k = n+c-1-b := Nat.mod_add_div _ _
    refine ⟨k,?_,show n ≤ c*k+b by omega⟩
    cases e : k with
    | zero =>
      apply Produces.of_le
      intro x
      simp [pile]
    | succ m =>
      apply route m
      rw [e,Nat.mul_succ] at div
      change c*m+b < n
      omega
  choose q hit budget using fun i => chooseCredit (fun x => C (x,i))
  have bound := sum_le_sum (s := univ) fun i _ => budget i
  simp only [ceilingMass,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at bound
  unfold ceilingMass at mass
  rw [Fintype.sum_prod_type,sum_comm] at mass
  apply independent_fiber_packet_delivery C q goal hit
  apply base
  by_contra! small
  have le := Nat.mul_le_mul_left c (show (∑ i, q i) ≤ threshold-1 by omega)
  rw [mul_comm (Fintype.card I)] at bound
  omega

omit [Fintype V] [DecidableEq V] in
theorem double_at_twice
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (D : Config I) (big : 2*p ≤ ∑ i, D i) : Produces H D (pile t 2) := by
  obtain ⟨U,sub,sz⟩ := subconfig_of_size D p (by omega)
  have eq : U+(D-U) = D := by ext x; exact Nat.add_sub_of_le (sub x)
  have sz2 : p ≤ ∑ i, (D-U) i := by
    have add : (∑ i, U i) + (∑ i, (D-U) i) = ∑ i, D i := by
      rw [← sum_add_distrib]; simp only [← Pi.add_apply,eq]
    omega
  have twice := (base U sz.ge).add (base (D-U) sz2)
  rw [eq,RootTree.join_pile] at twice
  exact twice

theorem pentagon_large_partner (f : Row.Frame G r)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (ratio : 4*Fintype.card I ≤ p+3) :
    (∀ C : Config (V × I), 5*p ≤ ∑ z, C z → Solvable (G □ H) C (r,t)) ∧
    (∀ C : Config (V × I), 5*p < ceilingMass C → Produces (G □ H) C (pile (r,t) 2)) := by
  have ord := order_le_rooted_sufficient t base
  have nonempty : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨t⟩
  constructor
  · exact linear_partner_graham 4 5 p (by decide)
      (fun k D h => Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt
        f.cover D (k+1) (by omega)) base (by omega)
  intro C h
  have chooseCredit (D : Config V) : ∃ k, Produces G D (pile r k) ∧
      ceilingMass D ≤ 2*k+4 ∧ (0 < k → ceilingMass D < 2*k+4) := by
    by_cases low : ceilingMass D ≤ 4
    · refine ⟨0,?_,low,by omega⟩
      apply Produces.of_le
      intro x
      simp [pile]
    let k := (ceilingMass D - 2)/2
    have pos : 0 < k := by unfold k; omega
    refine ⟨k,?_,by unfold k; omega,by unfold k; omega⟩
    have route := Row.odd_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt
      f.cover D (k-1) (by unfold k; omega)
    rwa [Nat.sub_add_cancel pos] at route
  choose q hit budget strict using fun i => chooseCredit (fun x => C (x,i))
  apply independent_fiber_packet_delivery C q 2 hit
  apply double_at_twice base
  by_contra! small
  unfold ceilingMass at h
  rw [Fintype.sum_prod_type,sum_comm] at h
  by_cases active : ∃ i, 0 < q i
  · obtain ⟨i,hi⟩ := active
    have bound := sum_lt_sum (s := univ) (fun i _ => budget i)
      ⟨i,mem_univ _,strict i hi⟩
    simp only [ceilingMass,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at bound
    omega
  push Not at active
  have zero : (∑ i, q i) = 0 := sum_eq_zero fun i _ => by have := active i; omega
  have bound := sum_le_sum (s := univ) fun i _ => budget i
  simp only [ceilingMass,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at bound
  omega

end Pebbling
#print axioms Pebbling.ceiling_partner_demand
#print axioms Pebbling.double_at_twice
#print axioms Pebbling.pentagon_large_partner
