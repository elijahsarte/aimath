import OrderBypass
import BypassPay
namespace Pebbling
open Finset SimpleGraph Transport
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r x : V} {W K L : Config V} {A : Finset V}

theorem order_four (last : ∀ a ∈ A, LastTwo G r x a)
    (total : (∑ z,W z) = 2) (support : ∀ i, i ∉ A → W i = 0) :
    Produces G (W + pile x 4) (pile r 2) := by
  have route (i) (_ : i ∈ (univ : Finset V)) :
      Produces G (pile i (W i) + pile x (2*W i)) (pile r (W i)) := by
    by_cases hi : i ∈ A
    · have e := last i hi
      have go := (Produces.of_le (le_refl (pile i (W i)))).add (Produces.pairs e.1 (W i))
      rw [RootTree.join_pile,← two_mul] at go
      exact go.trans (Produces.pairs e.2.1 _)
    apply Produces.of_le
    intro z
    simp [support i hi,pile]
  have all := Produces.sum univ _ _ route
  have stock : (∑ i,pile i (W i)) = W := by ext z; simp [pile]
  have sum (v : V) (f : V → ℕ) : (∑ i,pile v (f i)) = pile v (∑ i,f i) := by
    ext z
    by_cases eq : z = v <;> simp [pile,eq]
  rw [sum_add_distrib,stock,sum,sum,← mul_sum,total] at all
  exact all

theorem OrderBypass.impossible (h : OrderBypass G r x A K L) : False := by
  classical
  obtain ⟨D,E,F,g,t⟩ := tally h.paths
  let R := K-D
  have eq : D+R = K := by
    ext z
    exact Nat.add_sub_of_le (t.stock z)
  have size := congrArg (fun T : Config V => ∑ z,T z) eq
  simp only [Pi.add_apply,sum_add_distrib,t.single,h.total] at size
  have move := wave_send (U := R) (fun z hz =>
    (h.donors z (hz.trans_le (Nat.sub_le (K z) _))).1)
  rw [show (∑ z,R z) = 3 by omega] at move
  have rest := (Produces.of_le (le_refl (pile x 1))).add move
  rw [RootTree.join_pile] at rest
  have win := (t.route.add rest).trans (order_four h.last t.total t.dest)
  apply h.bad
  refine (Produces.of_le ?_).trans win
  intro z
  have c := congrFun eq z
  simp only [Pi.add_apply] at c ⊢
  omega

end Pebbling
#print axioms Pebbling.OrderBypass.impossible
