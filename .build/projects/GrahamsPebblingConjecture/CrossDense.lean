import CrossUnit
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} {p : ℕ}

theorem CrossFamily.dense (h : CrossFamily G) (large : 20 ≤ Fintype.card V)
    [DecidableRel H.Adj]
    (many : ∀ t, RootCodegree H t (8*(univ.filter fun i => i ≠ t ∧ ¬H.Adj i t).card))
    (budget : ∀ t, Fintype.card V * Fintype.card I +
      3*(univ.filter fun i => i ≠ t ∧ ¬H.Adj i t).card ≤ Fintype.card V*p) :
    Sufficient (G □ H) (Fintype.card V*p) := by
  intro C mass ⟨r,t⟩
  choose c deliver bound help using fun i => h.tight_route (by omega) r (fun x => C (x,i))
  by_contra bad
  have fail : ¬Solvable H c t := fun go => bad (independent_fiber_delivery C c deliver go)
  let S := univ.filter fun i => H.Adj i t
  let F := univ.filter fun i => i ≠ t ∧ ¬H.Adj i t
  let M := fun i => ∑ x,C (x,i)
  let P := fun i => ∑ x,C (x,i)/2
  have adj : ∀ i ∈ S, H.Adj i t := fun _ hi => (mem_filter.mp hi).2
  have pool : M t + (∑ i ∈ S,P i) < Fintype.card V :=
    vertical_pool C _ adj (fun A a => h.sufficient (by omega) A a r) bad
  have limit (i : I) (hi : i ∈ S) (w : I) (e : H.Adj w i) :
      c i + c w/2 ≤ 1 := by
    by_contra! big
    apply fail
    refine (cross_pool {w} (by simpa using e)).trans
      ((Produces.of_le ?_).trans (Produces.move (adj i hi)))
    intro x
    by_cases eq : x=i <;> simp [pile,eq]; omega
  have far (w : I) (hw : w ∈ F) : ∃ A : Finset I, 8*F.card ≤ A.card ∧
      ∀ i ∈ A, i ∈ S ∧ c i+c w/2 ≤ 1 := by
    obtain ⟨A,num,edges⟩ := many t w (mem_filter.mp hw).2.1 (mem_filter.mp hw).2.2
    refine ⟨A,num,fun i hi => ?_⟩
    have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ _,(edges i hi).2⟩
    exact ⟨hi',limit i hi' w (edges i hi).1⟩
  obtain ⟨A,d,num,locked,cap⟩ : ∃ (A : Finset I) (d : ℕ),
      d*F.card ≤ A.card ∧ (∀ i ∈ A, i ∈ S ∧ c i = 0) ∧
      ∀ i ∈ F, M i ≤ Fintype.card V+3+d := by
    by_cases heavy : ∃ w ∈ F, 2 ≤ c w
    · obtain ⟨w,hw,hw'⟩ := heavy
      obtain ⟨A,num,use⟩ := far w hw
      refine ⟨A,8,num,fun i hi => ⟨(use i hi).1,by have := (use i hi).2; omega⟩,?_⟩
      intro i hi
      obtain ⟨B,size,ok⟩ := far i hi
      have := card_pos.mpr ⟨i,hi⟩
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
      have := (ok x hx).2
      have b : M i ≤ max (Fintype.card V-1+4*c i) (7+8*c i) := bound i
      omega
    push Not at heavy
    refine ⟨∅,0,by simp,by simp,?_⟩
    intro i hi
    have := heavy i hi
    have b : M i ≤ max (Fintype.card V-1+4*c i) (7+8*c i) := bound i
    omega
  have localBound (i : I) (_ : i ∈ univ) :
      M i + (if i ∈ A then 1 else 0) + (if i=t then Fintype.card V else 0) ≤
        Fintype.card V+(if i ∈ F then 3+d else 0)+(if i=t then M t else 0)+
          (if i ∈ S then P i else 0) := by
    by_cases near : i ∈ S
    · have e := (adj i near).ne
      have short := cross_pool_limit ∅ (by simp)
        (show Solvable H (pile i (1+1)) t from Produces.move (adj i near)) fail
      simp at short
      have saved : M i ≤ Fintype.card V-1+c i+P i := help i (by omega)
      simp only [near,e,ite_true,ite_false]
      split
      · next hi => have := (locked i hi).2; omega
      · omega
    have na : i ∉ A := fun hi => near (locked i hi).1
    by_cases e : i=t
    · subst i; simp [na]; omega
    have fi : i ∈ F := mem_filter.mpr ⟨mem_univ _,e,by simpa [S] using near⟩
    simp [na,e,fi,near]
    simpa [Nat.add_assoc] using cap i fi
  have total := sum_le_sum localBound
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← sum_filter] at total
  simp [sum_const,smul_eq_mul,Nat.mul_comm] at total
  rw [Fintype.sum_prod_type,sum_comm] at mass
  change Fintype.card V*p ≤ ∑ i,M i at mass
  have bud : Fintype.card V * Fintype.card I + 3*F.card ≤ Fintype.card V*p := budget t
  omega
end Pebbling
#print axioms Pebbling.CrossFamily.dense
