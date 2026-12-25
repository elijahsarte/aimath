import CrossResidual
namespace Pebbling
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Config V} {t z : V}

omit [Fintype V] [DecidableEq V] in
theorem cross_pack (X S : Finset V) [DecidableRel G.Adj]
    (two : ∀ b ∈ S, 2 ≤ (X.filter (G.Adj b)).card)
    (apart : ∀ b ∈ S, ∀ c ∈ S, ∀ a ∈ X, G.Adj b a → G.Adj c a → b = c) :
    2*S.card ≤ X.card := by
  have lo := sum_le_sum (s := S) two
  have hi (a : V) (ha : a ∈ X) : (S.filter (fun b => G.Adj b a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    obtain ⟨bs,ba⟩ := mem_filter.mp hb
    obtain ⟨cs,ca⟩ := mem_filter.mp hc
    exact apart b bs c cs a ha ba ca
  have top := sum_le_sum (s := X) hi
  simp only [card_filter,sum_const,smul_eq_mul,mul_one] at lo top
  rw [sum_comm] at lo
  omega

theorem CrossResidual.stock (h : CrossResidual G t D) (A B : Finset V)
    [DecidableRel G.Adj] (near : ∀ a ∈ A, G.Adj a t)
    (two : ∀ b ∈ B, 2 ≤ (A.filter (G.Adj b)).card)
    (total : (∑ x,D x) = D t + D z + (∑ a ∈ A,D a) + ∑ b ∈ B,D b)
    (large : A.card+B.card+2 ≤ ∑ x,D x) :
    2 ≤ D z ∧ 2*(B.filter (fun b => 2 ≤ D b)).card ≤
      (A.filter (fun a => D a = 0)).card := by
  let X := A.filter (fun a => D a = 0)
  let S := B.filter (fun b => 2 ≤ D b)
  have packing : 2*S.card ≤ X.card := by
    apply cross_pack (G := G)
    · intro b hb
      obtain ⟨mem,heavy⟩ := mem_filter.mp hb
      apply (two b mem).trans
      apply card_le_card
      intro a ha
      obtain ⟨memA,ba⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨memA,h.vacant ba (near a memA) heavy⟩,ba⟩
    · intro b hb c hc a ha ba ca
      by_contra bc
      exact h.separate ba ca (near a (mem_filter.mp ha).1) bc
        (mem_filter.mp hb).2 (mem_filter.mp hc).2
  refine ⟨?_,packing⟩
  have left := sum_le_sum (s := A) (fun a ha =>
    show D a + (if D a = 0 then 1 else 0) ≤ 1 by
      have := h.near (near a ha)
      split <;> omega)
  have right := sum_le_sum (s := B) (fun b hb =>
    show D b ≤ 1+2*(if 2 ≤ D b then 1 else 0) by
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (A.filter (G.Adj b)).card by
        have := two b hb
        omega)
      have := h.far (mem_filter.mp ha).2 (near a (mem_filter.mp ha).1)
      split <;> omega)
  simp only [X,S,card_filter] at packing
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum] at left right
  have := h.empty
  omega

end Pebbling
#print axioms Pebbling.CrossResidual.stock
