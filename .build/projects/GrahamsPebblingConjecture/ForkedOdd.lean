import DeepEmpty
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r : V} {p : ℕ} {C : Config V}

theorem DeepFailure.impossible (h : DeepFailure G r p C) : False := by
  classical
  let R := univ.filter (fun i => 2 ≤ C i)
  have pick (i : V) : ∃ a, i ∈ R → C a = 0 ∧ LongWay G r i a ∧
      C i ≤ 3 ∧ ∀ j, 2 ≤ C j → LongWay G r j a → i = j := by
    by_cases active : i ∈ R
    · have hi := (mem_filter.mp active).2
      obtain ⟨a,_,_,_,_,_,_,_,many⟩ := h.fork i (h.deep hi)
      obtain ⟨x,_,u,s⟩ := many i
      have path : LongWay G r i a := ⟨x,u,s⟩
      exact ⟨a,fun _ => ⟨(h.empty hi path).1,path,h.exclusive hi many⟩⟩
    exact ⟨r,fun hi => (active hi).elim⟩
  choose g ok using pick
  have inj : Set.InjOn g (R : Set V) := by
    intro i hi j hj eq
    exact (ok i hi).2.2.2 j (mem_filter.mp hj).2 (eq.symm ▸ (ok j hj).2.1)
  have point (i : V) : (C i+1)/2 + (if i ∈ R.image g then 1 else 0) ≤
      1+(if i ∈ R then 1 else 0) := by
    by_cases hit : i ∈ R.image g
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
      simp [(ok j hj).1,hit]
    by_cases hi : i ∈ R
    · have := (ok i hi).2.2.1
      simp [hit,hi]; omega
    have lt : C i < 2 := by simpa [R] using hi
    simp [hit,hi]; omega
  have bound := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib,sum_add_distrib] at bound
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,sum_const,card_univ,smul_eq_mul,
    Nat.mul_one,Nat.cast_id,card_image_of_injOn inj] at bound
  have := h.order
  have big := h.big
  unfold ceilingMass at big
  omega

theorem forked_odd (fork : Forked G r)
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (Q : Config V) (big : p < ceilingMass Q) : Produces G Q (pile r 2) := by
  by_contra fail
  obtain ⟨B,mass,no,live⟩ := odd_minimal Q big fail
  exact (show DeepFailure G r p B from ⟨base,fork,mass,no,live⟩).impossible

end Pebbling
#print axioms Pebbling.forked_odd
