import CrossGroups
namespace Pebbling
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t z : V}

structure CrossPlan (G : SimpleGraph V) [DecidableRel G.Adj] (t z : V)
    (C : Config V) (n : ℕ) where
  U : Finset V
  X : Finset V
  T : Finset V
  D : Finset V
  S : Finset V
  b : ℕ
  Z : ℕ
  order : n = 2+U.card+X.card+b
  wide : 2 ≤ b
  room : T.card+D.card+S.card ≤ b
  separate : Disjoint D S
  packing : 2*(T.card+D.card) ≤ X.card
  near : ∀ a ∈ X, G.Adj a t
  far : ∀ v ∈ T ∪ D ∪ S, G.Adj z v
  two : ∀ v ∈ T ∪ D ∪ S, 2 ≤ (X.filter (G.Adj v)).card
  apart : ∀ v ∈ D, ∀ w ∈ D, shared G X v w → v = w
  nearPay : FuelOffer G t z 4 (packets U 1) U.card
  purePay : ∀ k, Produces G (pile z (8*k)) (pile t k)
  stock : pile z Z + packets U 1 + packets T 3 + packets D 2 + packets S 1 ≤ C
  mass : (∑ v,C v) ≤ Z+U.card+3*T.card+2*D.card+S.card

variable {C : Config V} {n : ℕ}

theorem CrossPlan.pack (p : CrossPlan G t z C n)
    {R L : Finset V} (rd : R ⊆ p.D) (ls : L ⊆ p.S)
    (free : ∀ b ∈ L, ∀ c ∈ R, ¬shared G p.X b c)
    (solo : ∀ b ∈ L, ∀ c ∈ L, shared G p.X b c → b = c) :
    2*(R.card+L.card) ≤ p.X.card := by
  have dis := p.separate.mono rd ls
  rw [← card_union_of_disjoint dis]
  apply cross_pack (G := G)
  · intro v hv
    apply p.two
    rcases mem_union.mp hv with h|h
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (rd h))))
    exact mem_union.mpr (.inr (ls h))
  intro b hb c hc a ha ba ca
  rcases mem_union.mp hb with hb|hb <;> rcases mem_union.mp hc with hc|hc
  · exact p.apart b (rd hb) c (rd hc) ⟨a,ha,ba,ca⟩
  · exact (free c hc b hb ⟨a,ha,ca,ba⟩).elim
  · exact (free b hb c hc ⟨a,ha,ba,ca⟩).elim
  exact solo b hb c hc ⟨a,ha,ba,ca⟩

theorem CrossPlan.direct (p : CrossPlan G t z C n) {a i : ℕ}
    (sum : i+a=4) (W : Finset V) (sub : W ⊆ p.T ∪ p.D ∪ p.S) :
    FuelOffer G t z (2*i) (packets W a) W.card := by
  apply offer_pool
  intro v hv
  have h := sub hv
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (p.X.filter (G.Adj v)).card by
    have := p.two v h
    omega)
  exact fuel_direct (p.far v h) (mem_filter.mp hw).2 (p.near w (mem_filter.mp hw).1) sum

end Pebbling
#print axioms Pebbling.CrossPlan.pack
