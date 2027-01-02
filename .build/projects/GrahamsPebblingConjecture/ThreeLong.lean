import SharedEnds
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {p : ℕ}

def ThreeLong (G : SimpleGraph V) (r : V) :=
  ∀ i, Deep G r i → ∃ S : Finset V, 3 ≤ S.card ∧ ∀ a ∈ S, LongWay G r i a

omit [Fintype V] in
theorem ThreeLong.two (ways : ThreeLong G r) : TwoLong G r := by
  intro i deep
  obtain ⟨S,card,reach⟩ := ways i deep
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have := card_erase_add_one ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (S.erase a).card by omega)
  exact ⟨b,a,(mem_erase.mp hb).1,reach b (mem_erase.mp hb).2,reach a ha⟩

theorem ThreeLong.odd (ways : ThreeLong G r)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (Q : Config V) (high : p < ceilingMass Q) : Produces G Q (pile r 2) := by
  by_contra bad
  have order := order_le_rooted_sufficient r base
  have eq : Fintype.card V = p := by
    by_contra ne
    exact bad (long_slack ways.two (by omega) base Q high)
  subst p
  obtain ⟨C,_,h,low,high,_⟩ := deep_boundary ways.two base Q high bad
  let Z := univ.filter fun z => C z%2 = 0
  let A := Z.erase r
  have point (i : V) : (C i+1)/2 + (if i ∈ Z then 1 else 0) = C i/2+1 := by
    simp [Z]
    split <;> omega
  have sum := sum_congr (s₁ := univ) rfl fun i _ => point i
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    smul_eq_mul,Nat.mul_one,Nat.cast_id] at sum
  have card : A.card+1 = Z.card := card_erase_add_one (show r ∈ Z by simp [Z,h.root])
  have budget : A.card + 2 ≤ pairMass C := by
    have := h.big
    unfold ceilingMass at this
    unfold pairMass
    omega
  have shape (i) (hi : 2 ≤ C i) : 3 ≤ A.card ∧ ∀ a ∈ A, LongWay G r i a := by
    obtain ⟨S,large,reach⟩ := ways i (h.deep hi)
    have sub : S ⊆ A := by
      intro a ha
      have := RootTree.mass_decompose C
      have := h.big
      obtain ⟨zero,ar⟩ := h.vacant (by omega) hi (reach a ha)
      exact mem_erase.mpr ⟨ar.ne,by simp [Z,zero]⟩
    have same := eq_of_subset_of_card_le sub (by omega)
    exact same ▸ (show 3 ≤ S.card ∧ ∀ a ∈ S, LongWay G r i a from ⟨large,reach⟩)
  have := h.floor
  obtain ⟨i,_,hi,_⟩ := pair_units (C := C) (by omega)
  have large := (shape i hi).1
  apply shared_ends h (by omega) A (card_pos.mp (by omega)) (by omega) _
    (fun j hj => (shape j hj).2)
  intro z zr za
  by_contra! no
  exact za (mem_erase.mpr ⟨zr,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)

theorem three_long_chain (ways : ∀ x, ThreeLong G x)
    (right : ∀ t, ∃ k, ExteriorChain k H t) (gp : Sufficient G p) :
    Sufficient (G □ H) (p * Fintype.card I) := by
  intro C large ⟨x,t⟩
  obtain ⟨_,h⟩ := right t
  rw [Nat.mul_comm] at large
  have b : ∀ D : Config V, p ≤ ∑ i,D i → Solvable G D x := fun D size => gp D size x
  exact h.product b ((ways x).odd b) C large

end Pebbling
#print axioms Pebbling.ThreeLong.two
#print axioms Pebbling.ThreeLong.odd
#print axioms Pebbling.three_long_chain
