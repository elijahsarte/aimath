import PentagonAffine
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem pentagon_linear (f : Row.Frame G r)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t) :
    let P := 4*p+4*Fintype.card I-3
    (∀ C : Config (V × I), P ≤ ∑ z, C z → Solvable (G □ H) C (r,t)) ∧
    (∀ C : Config (V × I), P < ceilingMass C → Produces (G □ H) C (pile (r,t) 2)) := by
  have ord := order_le_rooted_sufficient t base
  have nonempty : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨t⟩
  constructor
  · intro C size
    exact linear_partner_demand C 4 4 p 1 (by decide)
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
#print axioms Pebbling.pentagon_linear
