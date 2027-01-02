import CrossPairCorner

namespace Pebbling
open SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- Build a routing certificate backward along one edge with stock at its endpoint. -/
theorem stock_prepend {u v t : V} {p q : ℕ} {C : Config V}
    (edge : G.Adj u v) (route : Produces G (pile v p + C) (pile t q))
    (s : ℕ) :
    Produces G (pile u (2*(p-s)) + (pile v s + C)) (pile t q) := by
  rw [← add_assoc]
  have advance := (Produces.pairs edge (p-s)).add
    (Produces.of_le (le_refl (pile v s)))
  rw [fuel_join] at advance
  have enough : pile v p ≤ pile v (p-s+s) := by
    intro i
    by_cases h : i = v
    · simp [pile,h]
      omega
    · simp [pile,h]
  have stocked : pile v p + C ≤ pile v (p-s+s) + C := by
    intro i
    exact Nat.add_le_add_right (enough i) (C i)
  exact (advance.add (Produces.of_le (le_refl C))).trans
    ((Produces.of_le stocked).trans route)

theorem six_edge_middle_stock {s u v w x y t : V}
    (su : G.Adj s u) (uv : G.Adj u v) (vw : G.Adj v w)
    (wx : G.Adj w x) (xy : G.Adj x y) (yt : G.Adj y t) :
    Produces G (pile s 36 + (pile v 1 + (pile w 1 + pile x 1))) (pile t 1) := by
  have last := (Produces.pairs xy 2).trans (Produces.pairs yt 1)
  have start : Produces G (pile x 4 + (0 : Config V)) (pile t 1) := by
    simpa using last
  have atW := stock_prepend wx start 1
  have atV := stock_prepend vw atW 1
  have atU := stock_prepend uv atV 1
  have atS := stock_prepend su atU 0
  simpa only [add_zero, zero_add, show pile u 0 = 0 by ext i; simp [pile]] using atS

theorem six_edge_middle_empty {s u v w x y t : V} {C : Config V}
    (su : G.Adj s u) (uv : G.Adj u v) (vw : G.Adj v w)
    (wx : G.Adj w x) (xy : G.Adj x y) (yt : G.Adj y t)
    (different : [s,v,w,x].Nodup) (fuel : 36 ≤ C s)
    (bad : ¬ Solvable G C t) :
    C v = 0 ∨ C w = 0 ∨ C x = 0 := by
  by_contra! full
  obtain ⟨hv,hw,hx⟩ := full
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at different
  obtain ⟨⟨sv,sw,sx⟩,⟨vw',vx⟩,wx'⟩ := different
  apply bad
  apply Produces.trans (Produces.of_le _) (six_edge_middle_stock su uv vw wx xy yt)
  intro i
  by_cases hs : i = s
  · subst i
    simpa [pile, Pi.add_apply, sv, sw, sx] using fuel
  by_cases hvi : i = v
  · subst i
    simp [pile, Pi.add_apply, hs, vw', vx]
    omega
  by_cases hwi : i = w
  · subst i
    simp [pile, Pi.add_apply, hs, hvi, wx']
    omega
  by_cases hxi : i = x
  · subst i
    simp [pile, Pi.add_apply, hs, hvi, hwi]
    omega
  simp [pile, Pi.add_apply, hs, hvi, hwi, hxi]

variable {I : Type} [DecidableEq I] {H : SimpleGraph I}

/-- A route taking two steps in the right factor, three in the left,
and the final step in the right. The four indicated stocks save thirty at the corner. -/
theorem corner_four_stock {z y x r : V} {w b a t : I}
    (wb : H.Adj w b) (ba : H.Adj b a) (at' : H.Adj a t)
    (zy : G.Adj z y) (yx : G.Adj y x) (xr : G.Adj x r) :
    Produces (G □ H)
      (pile (z,w) 34 + (pile (z,b) 1 + (pile (z,a) 1 +
        (pile (y,a) 1 + pile (x,a) 1)))) (pile (r,t) 1) := by
  have last := Produces.pairs (G := G □ H) (boxProd_adj_right.mpr at') 1
    (v := (r,a)) (w := (r,t))
  have step := (Produces.pairs (G := G □ H) (boxProd_adj_left.mpr xr) 2
    (v := (x,a)) (w := (r,a))).trans last
  have start : Produces (G □ H) (pile (x,a) 4 + (0 : Config (V × I))) (pile (r,t) 1) := by
    simpa using step
  have third := stock_prepend (boxProd_adj_left.mpr yx) start 1 (u := (y,a))
  have fourth := stock_prepend (boxProd_adj_left.mpr zy) third 1 (u := (z,a))
  have fifth := stock_prepend (boxProd_adj_right.mpr ba) fourth 1 (u := (z,b))
  have sixth := stock_prepend (boxProd_adj_right.mpr wb) fifth 1 (u := (z,w))
  simpa only [add_zero] using sixth

end Pebbling
#print axioms Pebbling.stock_prepend
#print axioms Pebbling.six_edge_middle_stock
#print axioms Pebbling.six_edge_middle_empty
#print axioms Pebbling.corner_four_stock
