import CrossPathStock

namespace Pebbling
open SimpleGraph
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} {H : SimpleGraph I}

theorem far_fiber_stock_credit {u y x r : V} {w b : I}
    (uy : G.Adj u y) (yx : G.Adj y x) (xr : G.Adj x r) (wb : H.Adj w b) :
    Produces (G □ H) (pile (u,w) 4 + (pile (y,b) 1 + pile (x,b) 1)) (pile (r,b) 1) := by
  have start : Produces (G □ H) (pile (x,b) 2 + (0 : Config (V × I))) (pile (r,b) 1) := by
    simpa using Produces.move (boxProd_adj_left.mpr xr) (v := (x,b)) (w := (r,b))
  have atY := stock_prepend (boxProd_adj_left.mpr yx) start 1 (u := (y,b))
  have outside := stock_prepend (boxProd_adj_right.mpr wb) atY 1 (u := (y,w))
  have origin := stock_prepend (boxProd_adj_left.mpr uy) outside 0 (u := (u,w))
  simpa only [add_zero, zero_add, show pile (y,w) 0 = 0 by ext i; simp [pile]]
    using origin

theorem far_fiber_stock_forty {u y x y' x' r : V} {w b a t : I}
    (uy : G.Adj u y) (yx : G.Adj y x) (xr : G.Adj x r)
    (uy' : G.Adj u y') (yx' : G.Adj y' x') (xr' : G.Adj x' r)
    (wb : H.Adj w b) (ba : H.Adj b a) (at' : H.Adj a t) :
    Produces (G □ H) (pile (u,w) 40 +
      ((pile (y,b) 1 + pile (x,b) 1) + (pile (y',b) 1 + pile (x',b) 1)))
      (pile (r,t) 1) := by
  have credits := (far_fiber_stock_credit uy yx xr wb).add
    (far_fiber_stock_credit uy' yx' xr' wb)
  rw [add_add_add_comm, fuel_join, fuel_join] at credits
  have aided := credits.trans (Produces.move (boxProd_adj_right.mpr ba))
  have pure : Produces (G □ H) (pile (u,w) 32) (pile (r,a) 1) := by
    apply (Produces.pairs (boxProd_adj_left.mpr uy) 16 (w := (y,w))).trans
    apply (Produces.pairs (boxProd_adj_left.mpr yx) 8 (w := (x,w))).trans
    apply (Produces.pairs (boxProd_adj_left.mpr xr) 4 (w := (r,w))).trans
    apply (Produces.pairs (boxProd_adj_right.mpr wb) 2 (w := (r,b))).trans
    exact Produces.move (boxProd_adj_right.mpr ba)
  have together := aided.add pure
  rw [add_right_comm, fuel_join, fuel_join] at together
  exact together.trans (Produces.move (boxProd_adj_right.mpr at'))

end Pebbling
#print axioms Pebbling.far_fiber_stock_credit
#print axioms Pebbling.far_fiber_stock_forty
