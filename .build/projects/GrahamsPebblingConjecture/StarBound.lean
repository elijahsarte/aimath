import StarReduction
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem degree_center (ways : TwoLong G r)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (N : Finset V) (cover : ∀ z, G.Adj z r → z ∈ N)
    (center : ∀ i, i ≠ t → H.Adj i t)
    (C : Config (V × I)) (size : Fintype.card I*p+N.card/2 ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  by_contra bad
  obtain ⟨J,ft,de,s,D,K,_,_,lo,hi,_⟩ := star_reduction ways base N cover center C size bad
  omega

theorem small_center (ways : TwoLong G r)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (N : Finset V) (cover : ∀ z, G.Adj z r → z ∈ N) (small : N.card ≤ 3)
    (seed : ∀ T D : Config V, ceilingMass D = p+1 →
      2*p ≤ (∑ x,T x)+∑ x,D x → Solvable (withClique G Bool) (prismStock T D) (r,false))
    (center : ∀ i, i ≠ t → H.Adj i t)
    (C : Config (V × I)) (size : Fintype.card I*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  by_contra bad
  obtain ⟨J,ft,de,s,D,K,cen,_,lo,hi,cost,mass,fail⟩ :=
    star_reduction (d := 0) ways base N cover center C size bad
  have card : (univ.erase s).card+1 = Fintype.card J := by
    simpa only [card_univ] using card_erase_add_one (mem_univ s)
  obtain ⟨i,eq⟩ := card_eq_one.mp (show (univ.erase s).card = 1 by omega)
  have ne := (mem_erase.mp (show i ∈ univ.erase s by simp [eq])).1
  rw [Fintype.sum_prod_type,sum_comm,← sum_erase_add _ _ (mem_univ s),eq,sum_singleton,
    show Fintype.card J = 2 by omega] at mass
  have win := seed (fiberAt D s) (fiberAt D i) (cost i ne) (by unfold fiberAt; omega)
  exact fail ((Produces.of_le (distinct_supply D ne.symm)).trans (edge_prism_lift (cen i ne) win))
end Pebbling
#print axioms Pebbling.degree_center
#print axioms Pebbling.small_center
