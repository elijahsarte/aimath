import CrossPathStock

namespace Pebbling
open SimpleGraph
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} {H : SimpleGraph I}

theorem corner_square_stock {u y x r : V} {w b a t : I}
    (uy : G.Adj u y) (yx : G.Adj y x) (xr : G.Adj x r)
    (wb : H.Adj w b) (ba : H.Adj b a) (at' : H.Adj a t) :
    Produces (G □ H)
      (pile (u,w) 28 + (pile (y,b) 1 + (pile (y,a) 1 +
        (pile (x,a) 1 + pile (x,b) 1)))) (pile (r,t) 1) := by
  have first : Produces (G □ H)
      (pile (y,w) 2 + (pile (y,b) 1 + (pile (y,a) 1 + pile (x,a) 1)))
      (pile (r,a) 1) := by
    have q : Produces (G □ H) (pile (x,a) 2 + (0 : Config (V × I)))
        (pile (r,a) 1) := by
      simpa using (Produces.move (boxProd_adj_left.mpr xr) (v := (x,a)) (w := (r,a)))
    have p := stock_prepend (boxProd_adj_left.mpr yx) q 1 (u := (y,a))
    have l := stock_prepend (boxProd_adj_right.mpr ba) p 1 (u := (y,b))
    have h := stock_prepend (boxProd_adj_right.mpr wb) l 1 (u := (y,w))
    simpa only [add_zero] using h
  have crossed : Produces (G □ H) (pile (x,w) 2 + pile (x,b) 1) (pile (r,b) 1) := by
    have q := (Produces.move (G := G □ H) (boxProd_adj_right.mpr wb) (v := (x,w)) (w := (x,b))).add
      (Produces.of_le (le_refl (pile (x,b) 1)))
    rw [fuel_join] at q
    exact q.trans (Produces.move (boxProd_adj_left.mpr xr))
  have straight : Produces (G □ H) (pile (x,w) 4) (pile (r,b) 1) :=
    (Produces.pairs (G := G □ H) (boxProd_adj_left.mpr xr) 2 (v := (x,w)) (w := (r,w))).trans
      (Produces.move (boxProd_adj_right.mpr wb))
  have together := crossed.add straight
  rw [add_right_comm, fuel_join, fuel_join] at together
  have second : Produces (G □ H) (pile (y,w) 12 + pile (x,b) 1) (pile (r,a) 1) :=
    ((Produces.pairs (G := G □ H) (boxProd_adj_left.mpr yx) 6 (v := (y,w)) (w := (x,w))).add
      (Produces.of_le (le_refl (pile (x,b) 1)))).trans
        (together.trans (Produces.move (boxProd_adj_right.mpr ba)))
  have packed := first.add second
  rw [add_add_add_comm, fuel_join, fuel_join] at packed
  apply Produces.trans _ (Produces.move (boxProd_adj_right.mpr at'))
  exact ((Produces.pairs (G := G □ H) (boxProd_adj_left.mpr uy) 14 (v := (u,w)) (w := (y,w))).add
    (Produces.of_le (le_refl _))).trans (by simpa only [add_assoc] using packed)

end Pebbling
#print axioms Pebbling.corner_square_stock
