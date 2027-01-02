import CrossPathStock

namespace Pebbling
open SimpleGraph
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} {H : SimpleGraph I}

theorem corner_triplet_credit {u y x r : V} {w b a : I}
    (uy : G.Adj u y) (yx : G.Adj y x) (xr : G.Adj x r)
    (wb : H.Adj w b) (ba : H.Adj b a) :
    Produces (G □ H)
      (pile (u,w) 4 + (pile (y,b) 1 + (pile (y,a) 1 + pile (x,a) 1)))
      (pile (r,a) 1) := by
  have q : Produces (G □ H) (pile (x,a) 2 + (0 : Config (V × I)))
      (pile (r,a) 1) := by
    simpa using (Produces.move (boxProd_adj_left.mpr xr) (v := (x,a)) (w := (r,a)))
  have p := stock_prepend (boxProd_adj_left.mpr yx) q 1 (u := (y,a))
  have l := stock_prepend (boxProd_adj_right.mpr ba) p 1 (u := (y,b))
  have h := stock_prepend (boxProd_adj_right.mpr wb) l 1 (u := (y,w))
  have i := stock_prepend (boxProd_adj_left.mpr uy) h 0 (u := (u,w))
  simpa only [add_zero, zero_add, show pile (y,w) 0 = 0 by ext j; simp [pile]] using i

theorem corner_two_triplets {u y x y' x' r : V} {w b a t : I}
    (uy : G.Adj u y) (yx : G.Adj y x) (xr : G.Adj x r)
    (uy' : G.Adj u y') (yx' : G.Adj y' x') (xr' : G.Adj x' r)
    (wb : H.Adj w b) (ba : H.Adj b a) (at' : H.Adj a t) :
    Produces (G □ H)
      (pile (u,w) 8 + ((pile (y,b) 1 + (pile (y,a) 1 + pile (x,a) 1)) +
        (pile (y',b) 1 + (pile (y',a) 1 + pile (x',a) 1))))
      (pile (r,t) 1) := by
  have combined := (corner_triplet_credit uy yx xr wb ba).add
    (corner_triplet_credit uy' yx' xr' wb ba)
  rw [add_add_add_comm, fuel_join, fuel_join] at combined
  exact combined.trans (Produces.move (boxProd_adj_right.mpr at'))

end Pebbling
#print axioms Pebbling.corner_triplet_credit
#print axioms Pebbling.corner_two_triplets
