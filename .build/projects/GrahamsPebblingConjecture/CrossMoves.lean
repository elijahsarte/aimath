import CrossAllocation
namespace Pebbling
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t z a b c : V}

theorem fuel_branch (zb : G.Adj z b) (ba : G.Adj b a)
    {i j : ℕ} (sum : i+j=2) :
    Produces G (pile z (2*i) + pile b j) (pile a 1) := by
  have h := (Produces.pairs zb i).add
    (Produces.of_le (G := G) (le_refl (pile b j)))
  rw [fuel_join, sum] at h
  exact h.trans (.move ba)

theorem fuel_pair {A B : Config V} {m n : ℕ} (at' : G.Adj a t)
    (first : Produces G (pile z m + A) (pile a 1))
    (second : Produces G (pile z n + B) (pile a 1)) :
    FuelOffer G t z (m+n) (A+B) 1 := by
  have h := first.add second
  rw [add_add_add_comm, fuel_join, fuel_join] at h
  exact FuelOffer.one (h.trans (.move at'))

theorem fuel_mixed (zb : G.Adj z b) (ba : G.Adj b a)
    (ca : G.Adj c a) (at' : G.Adj a t) :
    FuelOffer G t z 2 (pile b 1 + pile c 2) 1 := by
  have h := (fuel_branch zb ba (i:=1) (j:=1) rfl).add (.move ca)
  rw [add_assoc, fuel_join] at h
  exact FuelOffer.one (h.trans (.move at'))

theorem fuel_twins (zb : G.Adj z b) (ba : G.Adj b a)
    (zc : G.Adj z c) (ca : G.Adj c a) (at' : G.Adj a t) :
    FuelOffer G t z 4 (pile b 1 + pile c 1) 1 :=
  fuel_pair at' (fuel_branch zb ba (i:=1) rfl) (fuel_branch zc ca (i:=1) rfl)

theorem fuel_direct (zb : G.Adj z b) (ba : G.Adj b a)
    (at' : G.Adj a t) {i j : ℕ} (sum : i+j=4) :
    FuelOffer G t z (2*i) (pile b j) 1 := by
  have h := (Produces.pairs zb i).add
    (Produces.of_le (G := G) (le_refl (pile b j)))
  rw [fuel_join, sum] at h
  exact FuelOffer.one ((h.trans (.pairs ba 2)).trans (.move at'))

theorem fuel_near (zb : G.Adj z b) (ba : G.Adj b a)
    (at' : G.Adj a t) : FuelOffer G t z 4 (pile a 1) 1 := by
  have h := ((Produces.pairs zb 2).trans (.move ba)).add
    (Produces.of_le (G := G) (le_refl (pile a 1)))
  rw [fuel_join] at h
  exact FuelOffer.one (h.trans (.move at'))

theorem fuel_pure (zb : G.Adj z b) (ba : G.Adj b a)
    (at' : G.Adj a t) (r : ℕ) : Produces G (pile z (8*r)) (pile t r) := by
  rw [show 8*r=2*(2*(2*r)) by omega]
  exact ((Produces.pairs zb _).trans (.pairs ba _)).trans (.pairs at' _)
end Pebbling
#print axioms Pebbling.fuel_mixed
#print axioms Pebbling.fuel_twins
#print axioms Pebbling.fuel_direct
#print axioms Pebbling.fuel_near
#print axioms Pebbling.fuel_pure
