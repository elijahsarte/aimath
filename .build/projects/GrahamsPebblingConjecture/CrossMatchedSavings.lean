import CrossPairMass

namespace Pebbling
open Finset SimpleGraph
variable {I : Type} [DecidableEq I]

theorem matched_savings (A B E : Finset I) (g : I → I) (L : I → ℕ) (n d : ℕ)
    (eb : E ⊆ B) (inside : E.image g ⊆ A) (unique : Set.InjOn g E)
    (smallA : ∀ a ∈ A, L a ≤ n) (smallB : ∀ b ∈ B, L b ≤ n)
    (charge : ∀ b ∈ E, L b + L (g b) + d ≤ 2*n) :
    (∑ a ∈ A,L a) + (∑ b ∈ B,L b) + d*E.card ≤ A.card*n + B.card*n := by
  have summed := sum_le_sum charge
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_const,smul_eq_mul,
    ← sum_image unique] at summed
  have left := sum_le_sum (s := A \ E.image g) (fun a ha => smallA a (mem_sdiff.mp ha).1)
  have right := sum_le_sum (s := B \ E) (fun b hb => smallB b (mem_sdiff.mp hb).1)
  rw [sum_const,smul_eq_mul] at left right
  have cardA := card_sdiff_add_card_eq_card inside
  have cardB := card_sdiff_add_card_eq_card eb
  rw [card_image_of_injOn unique] at cardA
  have dA := congrArg (fun x : ℕ => x*n) cardA
  have dB := congrArg (fun x : ℕ => x*n) cardB
  simp only [Nat.add_mul] at dA dB
  have sumA := sum_sdiff (f := L) inside
  have sumB := sum_sdiff (f := L) eb
  rw [show 2*n = n+n by omega,Nat.mul_add] at summed
  rw [Nat.mul_comm d E.card]
  omega

variable [Fintype I] {H : SimpleGraph I} [DecidableRel H.Adj] {t z : I}

theorem CycleMatch.matched {f : CrossLayers H t z} (m : CycleMatch f) :
    ∃ E ⊆ f.B.erase m.b, (f.B.erase m.b).card ≤ E.card+1 ∧
      Set.InjOn m.matchEdge E ∧ ∀ i ∈ E, m.matchEdge i ∈ f.A \ {m.a,m.d} ∧ H.Adj i (m.matchEdge i) := by
  let B := f.B.erase m.b
  let E := B.filter fun i => m.matchEdge i ≠ m.d
  have sub : E ⊆ B := filter_subset ..
  have image : B.image m.matchEdge ⊆ insert m.d (E.image m.matchEdge) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    by_cases eq : m.matchEdge i=m.d
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (mem_image_of_mem m.matchEdge (mem_filter.mpr ⟨hi,eq⟩))
  have count := (card_le_card image).trans (card_insert_le ..)
  rw [card_image_of_injOn m.inj,card_image_of_injOn (m.inj.mono sub)] at count
  refine ⟨E,sub,count,m.inj.mono sub,?_⟩
  intro i hi
  obtain ⟨hi,nd⟩ := mem_filter.mp hi
  obtain ⟨place,edge⟩ := m.edges i hi
  obtain ⟨na,inside⟩ := mem_erase.mp place
  exact ⟨by simp [inside,na,nd],edge⟩

end Pebbling
#print axioms Pebbling.matched_savings
#print axioms Pebbling.CycleMatch.matched
