import CrossOddFuel
namespace Pebbling
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t z : V}

theorem CrossPlan.oddRoute {C : Config V} {n : ℕ} (p : CrossPlan G t z C n)
    (large : 8 ≤ n) (big : n < ceilingMass C)
    (low : p.Z/2 + p.T.card + p.D.card ≤ pairMass C) :
    Produces G C (pile t 2) := by
  have eq : ceilingMass C + pairMass C = ∑ x,C x := by
    unfold ceilingMass pairMass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by omega
  have far (b) (hb : b ∈ p.S) := p.far b (mem_union.mpr (.inr hb))
  obtain ⟨R,L,m,W,rd,ls,rc,lc,weq,wm,free⟩ := pair_mixed p.X p.D p.S p.near far
  obtain ⟨J,l,Y,jl,jc,yeq,yl,solo⟩ := pair_singles p.X L p.near (fun b hb => far b (ls hb))
  have indep := p.pack rd (jl.trans ls) (fun b hb => free b (jl hb)) solo
  have mass := p.mass
  have ord := p.order
  have count := p.room
  have pack := p.packing
  have size : p.T.card+m+R.card+2*l+J.card ≤ p.b := by omega
  have heavy : 2*(p.T.card+m+R.card) ≤ p.X.card := by omega
  have active : 0 < p.T.card+m+R.card+l+J.card → 2 ≤ p.X.card := by
    intro pos
    by_cases h : 0 < p.S.card
    · obtain ⟨b,hb⟩ := card_pos.mp h
      exact (p.two b (mem_union.mpr (.inr hb))).trans (card_filter_le ..)
    omega
  have isolated : R.card = 1 → p.T.card+m = 0 → 0 < l+J.card → 4 ≤ p.X.card := by
    intro single zero pos
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < L.card by omega)
    have extra := p.pack rd (show ({b} : Finset V) ⊆ p.S by simp [ls hb])
      (by intro c hc; rw [mem_singleton.mp hc]; exact free b hb)
      (by intro c hc d hd _; exact (mem_singleton.mp hc).trans (mem_singleton.mp hd).symm)
    rw [card_singleton] at extra
    omega
  have room := cross_room _ _ _ _ _ _ p.wide size heavy active isolated
  have first := (p.direct (a:=3) (i:=1) rfl p.T
    (fun b hb => mem_union.mpr (.inl (mem_union.mpr (.inl hb))))).join wm
  have second := (p.nearPay.join (p.direct (a:=2) (i:=2) rfl R
    (fun b hb => mem_union.mpr (.inl (mem_union.mpr (.inr (rd hb))))))).join yl
  have third := p.direct (a:=1) (i:=3) rfl J (fun b hb => mem_union.mpr (.inr (ls (jl hb))))
  refine odd_allocate C _ _ _ (0 : Config V) _ _ _ _ _ _ _ p.Z 0 ?_ (by omega) (by omega)
    size heavy indep room (Produces.of_le (by intro x; simp [pile])) first second third p.purePay
  apply le_trans _ p.stock
  rw [add_assoc _ (packets p.D 2),← weq,← yeq,add_zero]
  exact le_of_eq (by ac_rfl)

end Pebbling
#print axioms Pebbling.CrossPlan.oddRoute
