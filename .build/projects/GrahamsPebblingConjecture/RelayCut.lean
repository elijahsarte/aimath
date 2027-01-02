import RelayTally
namespace Pebbling.Transport
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K L : Config V} {A : Finset V}

theorem thin (no : ¬ Sends (capacity G K L A) src dst 2) :
    ∃ R B : Finset V, (∑ i ∈ Rᶜ,K i) ≤ 1 ∧ B.card ≤ 1 ∧
      (∀ i ∈ R, ∀ j, G.Adj i j → j ∉ A ∧ (j ∈ R ∨ L j = 0 ∨ j ∈ B)) := by
  classical
  let c := capacity G K L A
  have pos : ∀ u v, 0 ≤ c u v := positive G K L A
  have ex : ∃ S : Finset (Node V), src ∈ S ∧ dst ∉ S ∧
      (∑ v ∈ S, ∑ u ∈ Sᶜ,c v u) ≤ 1 := by
    by_contra! h
    exact no (integral c pos _ _ _ (by intro S a b; have := h S a b; omega))
  obtain ⟨S,hs,ht,low⟩ := ex
  have row (v) (hv : v ∈ S) : (∑ u ∈ Sᶜ,c v u) ≤ 1 :=
    (single_le_sum (f := fun i => ∑ u ∈ Sᶜ,c i u)
      (fun _ _ => sum_nonneg fun _ _ => pos _ _) hv).trans low
  have one (v) (hv : v ∈ S) (u) (hu : u ∉ S) : c v u ≤ 1 :=
    (single_le_sum (f := c v) (fun _ _ => pos _ _) (mem_compl.mpr hu)).trans (row v hv)
  let R := univ.filter (fun i : V => leave i ∈ S)
  let B := univ.filter (fun i : V => enter i ∈ S ∧ leave i ∉ S ∧ 0 < L i)
  refine ⟨R,B,?_,?_,?_⟩
  · have sub : Rᶜ.image leave ⊆ Sᶜ := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      simpa [R] using hi
    have le := (sum_le_sum_of_subset_of_nonneg sub (f := c src)
      (fun _ _ _ => pos _ _)).trans (row src hs)
    rw [sum_image (by intro i _ j _ e; simpa [leave] using e)] at le
    change (∑ i ∈ Rᶜ,(K i : ℤ)) ≤ 1 at le
    exact_mod_cast le
  · have sub : B.image enter ⊆ S := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hi).2.1
    have le := (sum_le_sum_of_subset_of_nonneg sub (f := fun i => ∑ u ∈ Sᶜ,c i u)
      (fun _ _ _ => sum_nonneg fun _ _ => pos _ _)).trans low
    rw [sum_image (by intro i _ j _ e; simpa [enter] using e)] at le
    have bound : (∑ _i ∈ B,(1 : ℤ)) ≤ 1 := by
      apply le_trans _ le
      apply sum_le_sum
      intro i hi
      obtain ⟨_,out,z⟩ := (mem_filter.mp hi).2
      apply le_trans _ (single_le_sum (f := c (enter i)) (fun _ _ => pos _ _)
        (mem_compl.mpr out))
      simp [c,capacity,enter,leave]
      omega
    simpa using bound
  intro i hi j e
  have hj : enter j ∈ S := by
    by_contra out
    have bad := one _ (mem_filter.mp hi).2 _ out
    simp [c,capacity,leave,enter,e] at bad
  constructor
  · intro hit
    have bad := one _ hj _ ht
    simp [c,capacity,dst,enter,hit] at bad
  by_cases inside : leave j ∈ S
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,inside⟩)
  by_cases empty : L j = 0
  · exact Or.inr (Or.inl empty)
  exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,hj,inside,Nat.pos_of_ne_zero empty⟩))

end Pebbling.Transport
#print axioms Pebbling.Transport.thin
