import LongSlack
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r : V} {p : ℕ} {C : Config V}

def SplitLong (G : SimpleGraph V) (r : V) :=
  ∀ i, Deep G r i → ∃ x y a b, x ≠ y ∧ a ≠ b ∧ G.Adj i x ∧ G.Adj i y ∧
    LastTwo G r x a ∧ LastTwo G r y b

theorem LongFailure.split_size (h : LongFailure G r p C)
    (ways : TwoLong G r) (split : SplitLong G r) :
    p+4 ≤ ∑ z,C z := by
  by_contra! small
  have order := order_le_rooted_sufficient r h.base
  have pos (z : V) (e : G.Adj z r) : 0 < C z := by
    by_contra! low
    have room := empty_budget order h.big {z,r}
      (by simp [h.root,Nat.eq_zero_of_le_zero low])
    simp [e.ne] at room
    omega
  have := h.floor
  obtain ⟨i,j,hi,hj,pairs⟩ := pair_units (C := C) (by omega)
  obtain ⟨x,y,a,b,xy,ab,u,v,w,z⟩ := split i (h.deep hi)
  obtain ⟨c,_,_,⟨s,g,k⟩,_⟩ := ways j (h.deep hj)
  have win (l m q t : V) (d : l ≠ m) (e : q ≠ t) (il : G.Adj i l) (jm : G.Adj j m)
      (lq : LastTwo G r l q) (mt : LastTwo G r m t) : False :=
    h.fail (deep_double pairs (h.deep hi) (h.deep hj) d e
      (h.live i hi l il) (h.live j hj m jm) (pos q lq.2.1) (pos t mt.2.1) il jm lq mt)
  by_cases sx : s = x
  · exact win y x b a xy.symm ab.symm v (sx ▸ g) z w
  by_cases sy : s = y
  · exact win x y a b xy ab u (sy ▸ g) w z
  by_cases ac : a = c
  · exact win y s b c (Ne.symm sy) (ac ▸ ab.symm) v g z k
  exact win x s a c (Ne.symm sx) ac u g w k

theorem spread_odd (ways : TwoLong G r)
    (start : Fintype.card V < p ∨ SplitLong G r)
    (width : ∀ i, Deep G r i → ∃ S : Finset V, Fintype.card V+4 ≤ p+S.card ∧
      ∀ a ∈ S, LongWay G r i a)
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (Q : Config V) (big : p < ceilingMass Q) : Produces G Q (pile r 2) := by
  by_contra fail
  obtain ⟨B,mass,no,live⟩ := odd_minimal Q big fail
  have h : LongFailure G r p B := ⟨base,mass,no,live⟩
  have := h.floor
  have order := order_le_rooted_sufficient r base
  obtain ⟨i,_,hi,_⟩ := pair_units (C := B) (by omega)
  obtain ⟨S,n,reach⟩ := width i (h.deep hi)
  have size : p+4 ≤ ∑ z,B z := start.elim (fun _ => by omega) (h.split_size ways)
  have := h.tight ways size hi S reach
  omega

end Pebbling
#print axioms Pebbling.LongFailure.split_size
#print axioms Pebbling.spread_odd
