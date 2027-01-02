import CrossSavingsSum
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} [DecidableRel H.Adj]
    {t z : I} {r : V} {C : Config (V × I)}

structure LongInterface (H : SimpleGraph I) [DecidableRel H.Adj] (t z : I)
    (A B W : Finset I) : Prop where
  first : CrossCore H t {z}
  second : CrossCore H t (insert z (A ∪ B))
  dis : Disjoint A B
  out : z ∉ A ∪ B
  near : ∀ a ∈ W, H.Adj a t
  far : ∀ b ∈ B, H.Adj z b
  sub : A ⊆ W
  size : W.card ≤ B.card+1
  two : ∀ b ∈ B, 2 ≤ (W.filter (H.Adj b)).card
  link : ∀ b ∈ B, ∃ a ∈ A, H.Adj b a
  expand : ∀ X ⊆ B, ∀ Y ⊆ A, (∀ b ∈ X, ∀ a ∈ A, H.Adj b a → a ∈ Y) →
    X.card ≤ Y.card+1

theorem CrossFamily.long {A B W : Finset I} (h : CrossFamily G)
    (large : 8 ≤ Fintype.card V) (f : LongInterface H t z A B W)
    (order : 34 ≤ Fintype.card V+(B.card+1)) (wide : 14 ≤ B.card+1)
    (room : 64 ≤ Fintype.card V+2*(B.card+1))
    (mass : Fintype.card I*Fintype.card V ≤ ∑ y,C y) :
    Solvable (G □ H) C (r,t) := by
  by_contra bad
  let n := Fintype.card V
  let L := layerCost C
  obtain ⟨e,k,eq,pos,two,go,cap⟩ := f.first.fuel h large mass bad
  obtain ⟨c,fail,cz,credit⟩ := cycle_credit h large bad go
  have near (a) (ha : a ∈ A) := f.near a (f.sub ha)
  have az (a) (ha : a ∈ A) : a ≠ z := fun e => f.out (mem_union.mpr (.inl (e ▸ ha)))
  have small (a) (ha : a ∈ A) : L a ≤ n := by
    have lim := cross_pool_limit ∅ (by simp)
      (show Solvable H (pile a (1+1)) t from Produces.move (near a ha)) fail
    simp at lim
    exact le_of_not_gt fun gt => by have := (credit a (az a ha)).2 gt; omega
  have pick (b : I) : ∃ a, b ∈ B → a ∈ A ∧ H.Adj b a := by
    by_cases hb : b ∈ B
    · obtain ⟨a,ha,edge⟩ := f.link b hb
      exact ⟨a,fun _ => ⟨ha,edge⟩⟩
    exact ⟨t,fun m => (hb m).elim⟩
  choose g ok using pick
  have lim (b) (hb : b ∈ B) : c b+k/2 ≤ 3 := by
    rw [← cz]
    exact (cycle_limits (f.far b hb) (ok b hb).2 (near _ (ok b hb).1)
      (az _ (ok b hb).1).symm fail).1
  have bound : k ≤ 7 := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    have := lim b hb
    omega
  let E := B.filter fun i => n < L i
  let X := B.filter fun i => n ≤ L i
  let Y := A.filter fun i => L i < n
  let U := B.filter fun i => L i < n
  have expand : X.card ≤ Y.card+1 := by
    apply f.expand X (filter_subset ..) Y (filter_subset ..)
    intro b hb a ha edge
    obtain ⟨mb,act⟩ := mem_filter.mp hb
    have cb := (credit b (f.far b mb).ne.symm).1 act
    have ca := (cycle_limits (f.far b mb) edge (near a ha) (az a ha).symm fail).2 (by omega)
    exact mem_filter.mpr ⟨ha,lt_of_not_ge fun le => by
      have := (credit a (az a ha)).1 le; omega⟩
  have four (big : 4 ≤ k) : E.card = 0 := by
    by_contra! ne
    obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨mb,act⟩ := mem_filter.mp hb
    have := (credit b (f.far b mb).ne.symm).2 act
    have := lim b mb
    omega
  have six (big : 6 ≤ k) : X.card = 0 := by
    by_contra! ne
    obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨mb,act⟩ := mem_filter.mp hb
    have := (credit b (f.far b mb).ne.symm).1 act
    have := lim b mb
    omega
  have apart (b) (hb : b ∈ E) (d) (hd : d ∈ E) (a) (ha : a ∈ W)
      (ba : H.Adj b a) (da : H.Adj d a) : b = d := by
    by_contra ne
    exact bad (common_gateway ne ba da (f.near a ha) C
      (h.oddEight large r _ (mem_filter.mp hb).2) (h.oddEight large r _ (mem_filter.mp hd).2))
  have indep := (cross_pack W E (fun b hb => f.two b (mem_filter.mp hb).1) apart).trans f.size
  have price (b) (hb : b ∈ B) : L b + L (g b) ≤ 2*n :=
    gateway_charge (h.oddBoundEight large r).one (h.oddBoundEight large r).two C bad
      (ok b hb).2 (near _ (ok b hb).1)
  have inj : Set.InjOn g E := by
    intro b hb d hd eq
    have q := ok b (mem_filter.mp hb).1
    exact apart b hb d hd (g b) (f.sub q.1) q.2 (eq.symm ▸ (ok d (mem_filter.mp hd).1).2)
  have saves := cycle_savings n A B L g small (fun b hb => (ok b hb).1) price inj
  have split : U.card+X.card+1 = B.card+1 := by
    have := card_filter_add_card_filter_not (s := B) (fun i => L i < n)
    simpa [U,X] using this
  have enough := cross_cycle_budget n (B.card+1) e k (n+2*e) U.card X.card E.card Y.card
    (U.card+Y.card-E.card) order wide room le_rfl cap bound split indep four six expand (by omega)
  have loss := f.second.loss h large mass bad
  rw [sum_insert f.out,card_insert_of_notMem f.out,sum_union f.dis,card_union_of_disjoint f.dis,
      Nat.add_mul,Nat.add_mul,one_mul,eq] at loss
  simp only [U,X,Y,E,n,L] at saves enough split indep expand

  omega
end Pebbling
#print axioms Pebbling.CrossFamily.long
