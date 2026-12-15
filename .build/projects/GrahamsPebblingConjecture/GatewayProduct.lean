import CommonGateway
import FourCycle

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}

theorem single_far (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (double : ∀ i, i ≠ t → ¬ H.Adj i t →
      ∃ u v, u ≠ v ∧ H.Adj t u ∧ H.Adj t v ∧ H.Adj u i ∧ H.Adj v i)
    (unique : ∀ i j, i ≠ t → j ≠ t → ¬ H.Adj i t → ¬ H.Adj j t → i = j)
    (C : Config (V × I)) (size : Fintype.card I * p ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  by_cases all : ∀ i, i ≠ t → H.Adj i t
  · exact centered_product_sufficient G H r t p all base two C size
  push Not at all
  obtain ⟨z,zt,far⟩ := all
  obtain ⟨u,v,uv,a,b,c,d⟩ := double z zt far
  let S : Finset I := {t,u,v,z}
  let T : S := ⟨t,by simp [S]⟩
  let U : S := ⟨u,by simp [S]⟩
  let Y : S := ⟨v,by simp [S]⟩
  let Z : S := ⟨z,by simp [S]⟩
  have adj (i : I) (hi : i ∉ S) : H.Adj i T.val := by
    simp only [S,mem_insert,mem_singleton,not_or] at hi
    by_contra h
    exact hi.2.2.2 (unique i z hi.1 zt h far)
  apply retained_rooted_sufficient G H S r T p C size adj two
  have cover (i : S) : i = T ∨ i = U ∨ i = Y ∨ i = Z := by
    have h := i.property
    simp only [S,mem_insert,mem_singleton] at h
    simpa only [Subtype.ext_iff,T,U,Y,Z] using h
  have card : S.card = 4 := by
    simp [S,a.ne,b.ne,zt.symm,uv,c.ne,d.ne]
  intro D large
  have order : Fintype.card S = 4 := by simpa using card
  apply square_bound base two T U Y Z a b c d cover order D
  simpa using large

theorem gateway_product (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (double : ∀ i, i ≠ t → ¬ H.Adj i t →
      ∃ u v, u ≠ v ∧ H.Adj t u ∧ H.Adj t v ∧ H.Adj u i ∧ H.Adj v i)
    (gateway : ∀ i j, i ≠ t → j ≠ t → i ≠ j → ¬ H.Adj i t → ¬ H.Adj j t →
      ∃ u, H.Adj i u ∧ H.Adj j u ∧ H.Adj u t)
    (C : Config (V × I)) (size : Fintype.card I * p ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  classical
  by_contra fail
  let S := univ.filter fun i => i=t ∨ H.Adj i t ∨ p < ceilingMass (fiberAt C i)
  have mem (i : I) : i ∈ S ↔ i=t ∨ H.Adj i t ∨ p < ceilingMass (fiberAt C i) := by simp [S]
  let T : S := ⟨t,(mem t).mpr (Or.inl rfl)⟩
  have keep (i) (h : H.Adj t i) : i ∈ S := (mem i).mpr (Or.inr (Or.inl h.symm))
  have reach (i : I) : ∃ j : S, i ∉ S → H.Adj i j.val := by
    by_cases h : i ∈ S
    · exact ⟨T,fun no => (no h).elim⟩
    rw [mem] at h
    push Not at h
    obtain ⟨u,_,_,a,_,c,_⟩ := double i h.1 h.2.1
    exact ⟨⟨u,keep u a⟩,fun _ => c.symm⟩
  choose gate route using reach
  let K := H.induce (S : Set I)
  have dbl (i : S) (ne : i ≠ T) (h : ¬ K.Adj i T) :
      ∃ u v, u ≠ v ∧ K.Adj T u ∧ K.Adj T v ∧ K.Adj u i ∧ K.Adj v i := by
    obtain ⟨u,v,uv,a,b,c,d⟩ := double i.val (fun e => ne (Subtype.ext e)) h
    exact ⟨⟨u,keep u a⟩,⟨v,keep v b⟩,fun eq => uv (congrArg Subtype.val eq),a,b,c,d⟩
  have hot (i : S) (ne : i ≠ T) (h : ¬ K.Adj i T) : p < ceilingMass (fiberAt C i.val) :=
    (((mem i.val).mp i.property).resolve_left (fun e => ne (Subtype.ext e))).resolve_left h
  have uniq (i j : S) (it : i ≠ T) (jt : j ≠ T) (hi : ¬ K.Adj i T) (hj : ¬ K.Adj j T) : i=j :=
    Subtype.ext (unique_expensive_donor two gateway C fail (fun e => it (Subtype.ext e))
      (fun e => jt (Subtype.ext e)) (hot i it hi) (hot j jt hj))
  have sum : S.card*p + Sᶜ.card*p ≤ ∑ y, C y := by
    rw [← Nat.add_mul,add_comm S.card,card_compl_add_card]
    exact size
  have excess := omitted_layer_cost_of_unsolved G H S gate r T C _ _ sum route
    (fun D big => single_far base two dbl uniq D (by simpa using big)) fail
  have cheap (i) (hi : i ∈ Sᶜ) : layerCost C i ≤ p := by
    have no := mem_compl.mp hi
    rw [mem] at no
    exact le_of_not_gt (fun h => no (Or.inr (Or.inr h)))
  exact (not_le_of_gt excess) (by simpa using sum_le_sum cheap)

end Pebbling
#print axioms Pebbling.gateway_product
