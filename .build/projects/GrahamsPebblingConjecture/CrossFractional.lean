import CrossDominate
namespace Pebbling
open Finset SimpleGraph
variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} {p : ℕ}

theorem CrossFamily.fractional (h : CrossFamily G) (large : 12 ≤ Fintype.card V)
    (base : Sufficient H p) (q : ℕ) (positive : 0 < q)
    (W : I → Finset J) (root : I → J → I) (N : I → J → Finset I)
    (L weight : I → J → ℕ)
    (cover : ∀ t i, q ≤ ∑ j ∈ W t, if i ∈ insert (root t j) (N t j) then weight t j else 0)
    (adj : ∀ t, ∀ j ∈ W t, ∀ i ∈ N t j, H.Adj i (root t j))
    (pay : ∀ t, ∀ j ∈ W t, Solvable H (pile (root t j) (L t j+1)) t)
    (budget : ∀ t, q*((Fintype.card V-1)*Fintype.card I + 4*(p-1)+1) +
        (∑ j ∈ W t,weight t j * (if N t j = ∅ then 4*L t j+8-Fintype.card V
           else 8*L t j+12-Fintype.card V)) ≤ q*(Fintype.card V*p)) :
    Sufficient (G □ H) (Fintype.card V*p) := by
  intro C mass ⟨r,t⟩
  choose c deliver bound using fun i => h.route r (fun x => C (x,i))
  apply independent_fiber_delivery C c deliver
  by_contra fail
  have short : (∑ i,c i) < p := lt_of_not_ge fun le => fail (base c le t)
  let fee := fun i => 4*c i+8-Fintype.card V
  have over (i : I) (_ : i ∈ univ) :
      q*fee i ≤ ∑ j ∈ W t, weight t j *
          (if i ∈ insert (root t j) (N t j) then fee i else 0) := by
    apply (Nat.mul_le_mul_right _ (cover t i)).trans
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    split <;> simp
  have all := sum_le_sum over
  rw [← mul_sum,sum_comm] at all
  have cost (j : J) (hj : j ∈ W t) :
      (∑ i,weight t j * (if i ∈ insert (root t j) (N t j) then fee i else 0)) ≤
        weight t j * (if N t j = ∅ then 4*L t j+8-Fintype.card V
           else 8*L t j+12-Fintype.card V) := by
    rw [← mul_sum,← sum_filter,show univ.filter (fun i => i ∈ insert (root t j) (N t j)) =
        insert (root t j) (N t j) by ext; simp]
    apply Nat.mul_le_mul_left
    split
    next e =>
      have lim := cross_pool_limit ∅ (by simp) (pay t j hj) fail
      simp at lim
      simp [e,fee]
      omega
    exact cross_cover_fee _ (adj t j hj) large (pay t j hj) fail
  have paid := all.trans (sum_le_sum cost)
  have total := sum_le_sum (s := univ) (fun i _ =>
    show (∑ x,C (x,i)) ≤ Fintype.card V-1+4*c i+fee i by
      have := bound i; unfold fee; omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
    Nat.mul_comm _ (Fintype.card V-1),← mul_sum] at total
  rw [Fintype.sum_prod_type,sum_comm] at mass
  have low := Nat.mul_le_mul_left q (show Fintype.card V*p+1 ≤
    (Fintype.card V-1)*Fintype.card I+4*(p-1)+1+(∑ i,fee i) by omega)
  rw [Nat.mul_add q _ 1,Nat.mul_one,Nat.mul_add q _ (∑ i,fee i)] at low
  have := budget t
  omega

end Pebbling
#print axioms Pebbling.CrossFamily.fractional
