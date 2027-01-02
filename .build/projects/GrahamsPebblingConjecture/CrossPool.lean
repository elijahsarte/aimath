import CrossThreshold
namespace Pebbling
open Finset SimpleGraph
variable {I : Type} [DecidableEq I] {H : SimpleGraph I} {t w : I} {c : Config I}

theorem cross_pool (S : Finset I) (adj : ∀ i ∈ S, H.Adj i w) :
    Produces H c (pile w (c w + ∑ i ∈ S,c i/2)) := by
  have deliver : Produces H (∑ i ∈ S,pile i (2*(c i/2))) (pile w (∑ i ∈ S,c i/2)) := by
    induction S using Finset.induction_on with
    | empty =>
      apply Produces.of_le
      intro x
      simp [pile]
    | @insert i S hi ih =>
      rw [sum_insert hi,sum_insert hi,← fuel_join]
      exact (Produces.pairs (adj i (mem_insert_self ..)) _).add
        (ih (fun j hj => adj j (mem_insert_of_mem hj)))
  rw [← fuel_join]
  refine (Produces.of_le ?_).trans ((Produces.of_le (le_refl (pile w (c w)))).add deliver)
  intro x
  have ne : w ∉ S := fun hw => (adj w hw).ne rfl
  by_cases e : x = w
  · subst x; simp [pile,ne]
  by_cases f : x ∈ S <;> simp [pile,e,f]; omega

theorem cross_pool_limit (S : Finset I) (adj : ∀ i ∈ S, H.Adj i w)
    {L : ℕ} (pay : Solvable H (pile w (L+1)) t) (fail : ¬Solvable H c t) :
    2*c w + (∑ i ∈ S,c i) ≤ 2*L+S.card := by
  have cap : c w + (∑ i ∈ S,c i/2) ≤ L := by
    by_contra! more
    apply fail
    refine (cross_pool S adj).trans ((Produces.of_le ?_).trans pay)
    intro x
    by_cases e : x = w <;> simp [pile,e]; omega
  have h := sum_le_sum (s := S) (fun i _ => show c i ≤ 2*(c i/2)+1 by omega)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one] at h
  omega

end Pebbling
#print axioms Pebbling.cross_pool_limit
