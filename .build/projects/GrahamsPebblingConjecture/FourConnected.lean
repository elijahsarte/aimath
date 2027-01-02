import FourGather
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {p : ℕ} {C : Config V}

theorem LongFailure.five_boundary (h : LongFailure G r (Fintype.card V) C)
    (ways : TwoLong G r) (five : pairMass C = 5) :
    ∃ R B : Finset V, RootBoundary G r R B ∧ (∃ i ∈ R, Deep G r i) ∧ B.card ≤ 3 := by
  classical
  obtain ⟨x,a,w,U,count,sub,edge⟩ := h.four_gather ways five
  let P := C-(U+U)
  have point (z) : P z + (U z+U z) = C z := Nat.sub_add_cancel (by
    have := sub z
    simp only [Pi.add_apply]
    omega)
  have pay := wave_send edge
  rw [count] at pay
  have bad : ¬ Solvable G P r := by
    intro hit
    have both := hit.add (pay.trans (wave_four w))
    rw [RootTree.join_pile] at both
    apply h.fail
    refine (Produces.of_le ?_).trans both
    exact fun z => (point z).le
  have ex : ∃ i, 2 ≤ P i := by
    by_contra! none
    have eq : (∑ i,C i/2) = ∑ i,U i := sum_congr rfl fun i _ => by
      have := point i
      have := none i
      omega
    unfold pairMass at five
    omega
  obtain ⟨i,hi⟩ := ex
  let R := univ.filter fun z => Produces G P (pile z 2)
  let Z := univ.filter fun z => C z%2 = 0
  let B := Z.erase r \ R
  have inside : i ∈ R := by
    refine mem_filter.mpr ⟨mem_univ i,Produces.of_le ?_⟩
    intro z
    by_cases e : z = i <;> simp [pile,e,hi]
  have rr : r ∉ R := by
    intro hr
    apply bad
    refine (mem_filter.mp hr).2.trans (Produces.of_le ?_)
    intro z
    simp [pile]
    split <;> omega
  refine ⟨R,B,⟨?_,rr,by simp [B],Finset.disjoint_left.mpr fun _ hz hb => (mem_sdiff.mp hb).2 hz⟩,
    ⟨i,inside,h.deep (by have := point i; omega)⟩,?_⟩
  · intro u hu v e
    have hit := (mem_filter.mp hu).2
    have ne : v ≠ r := fun eq => bad (hit.trans (Produces.move (eq ▸ e)))
    refine ⟨ne,?_⟩
    by_cases hv : v ∈ R
    · exact Or.inl hv
    have zero : P v = 0 := by
      by_contra! live
      exact hv (mem_filter.mpr ⟨mem_univ _,wave_edge e (Nat.pos_of_ne_zero live) hit⟩)
    exact Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_filter.mpr
      ⟨mem_univ _,by have := point v; omega⟩⟩,hv⟩)
  have one (i : V) : (C i+1)/2 + (if i ∈ Z then 1 else 0) = C i/2+1 := by
    simp [Z]
    split <;> omega
  have eq := sum_congr (s₁ := univ) rfl fun i _ => one i
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    smul_eq_mul,Nat.mul_one,Nat.cast_id] at eq
  have card := card_erase_add_one (show r ∈ Z by simp [Z,h.root])
  have le : B.card ≤ (Z.erase r).card := card_le_card sdiff_subset
  have big := h.big
  unfold ceilingMass at big
  unfold pairMass at five
  omega

theorem four_connected_odd (ways : TwoLong G r) (conn : DeepConnected G r 4)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (Q : Config V) (high : p < ceilingMass Q) : Produces G Q (pile r 2) := by
  by_contra bad
  have order := order_le_rooted_sufficient r base
  have eq : Fintype.card V = p := by
    by_contra ne
    exact bad (long_slack ways (by omega) base Q high)
  subst p
  obtain ⟨D,_,h,_,k,R,B,cut,deep,_,upper,_⟩ := deep_boundary ways base Q high bad
  have := conn R B cut deep
  obtain ⟨S,A,sep,src,low⟩ := h.five_boundary ways (by omega)
  have := conn S A sep src
  omega

theorem four_connected_chain (ways : ∀ x, TwoLong G x) (conn : ∀ x, DeepConnected G x 4)
    (right : ∀ t, ∃ k, ExteriorChain k H t) (gp : Sufficient G p) :
    Sufficient (G □ H) (p * Fintype.card I) := by
  intro C large ⟨x,t⟩
  obtain ⟨_,h⟩ := right t
  rw [Nat.mul_comm] at large
  have b : ∀ D : Config V, p ≤ ∑ i,D i → Solvable G D x := fun D size => gp D size x
  exact h.product b (four_connected_odd (ways x) (conn x) b) C large

end Pebbling
#print axioms Pebbling.LongFailure.five_boundary
#print axioms Pebbling.four_connected_odd
#print axioms Pebbling.four_connected_chain
