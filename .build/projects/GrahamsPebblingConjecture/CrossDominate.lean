import CrossCoverFee
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} {p : ℕ}

theorem CrossFamily.dominate (h : CrossFamily G) (large : 12 ≤ Fintype.card V)
    (base : Sufficient H p)
    (W : I → Finset I) (N : I → I → Finset I) (L : I → I → ℕ)
    (cover : ∀ t i, ∃ w ∈ W t, i ∈ insert w (N t w))
    (adj : ∀ t, ∀ w ∈ W t, ∀ i ∈ N t w, H.Adj i w)
    (pay : ∀ t, ∀ w ∈ W t, Solvable H (pile w (L t w+1)) t)
    (budget : ∀ t, (Fintype.card V-1)*Fintype.card I + 4*(p-1) +
        (∑ w ∈ W t,(8*L t w+12-Fintype.card V)) + 1 ≤ Fintype.card V*p) :
    Sufficient (G □ H) (Fintype.card V*p) := by
  intro C mass ⟨r,t⟩
  choose c deliver bound using fun i => h.route r (fun x => C (x,i))
  apply independent_fiber_delivery C c deliver
  by_contra fail
  have short : (∑ i,c i) < p := lt_of_not_ge fun le => fail (base c le t)
  let fee := fun i => 4*c i+8-Fintype.card V
  have over (i : I) (_ : i ∈ univ) :
      fee i ≤ ∑ w ∈ W t, if i ∈ insert w (N t w) then fee i else 0 := by
    obtain ⟨w,hw,inside⟩ := cover t i
    have step := single_le_sum (s := W t)
      (f := fun j => if i ∈ insert j (N t j) then fee i else 0) (fun j _ => Nat.zero_le _) hw
    simpa [inside] using step
  have all := sum_le_sum over
  rw [sum_comm] at all
  have cost (w) (hw : w ∈ W t) :
      (∑ i,if i ∈ insert w (N t w) then fee i else 0) ≤ 8*L t w+12-Fintype.card V := by
    rw [← sum_filter,show univ.filter (fun i => i ∈ insert w (N t w)) =
        insert w (N t w) by ext; simp]
    exact cross_cover_fee _ (adj t w hw) large (pay t w hw) fail
  have paid := all.trans (sum_le_sum cost)
  have total := sum_le_sum (s := univ) (fun i _ =>
    show (∑ x,C (x,i)) ≤ Fintype.card V-1+4*c i+fee i by
      have := bound i; unfold fee; omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
    Nat.mul_comm _ (Fintype.card V-1),← mul_sum] at total
  rw [Fintype.sum_prod_type,sum_comm] at mass
  have := budget t
  omega
end Pebbling
#print axioms Pebbling.CrossFamily.dominate
