import RootCut
namespace Pebbling
open Finset SimpleGraph Transport
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : V} {K L : Config V}

theorem full_relay (base : ∀ D : Config V, Fintype.card V ≤ ∑ x,D x → Solvable G D r)
    (enough : 2 ≤ ∑ z,K z) (zero : K r = 0) (full : ∀ z, z ≠ r → 0 < L z) :
    Produces G (L+(K+K)) (pile r 2) := by
  classical
  have flow : Sends (capacity G K L {r}) src dst 2 := by
    by_contra no
    obtain ⟨R,B,cost,small,sep⟩ := thin no
    have ex : ∃ i ∈ R, 0 < K i := by
      by_contra! empty
      have z : (∑ i ∈ R,K i) = 0 := sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (empty i hi)
      have sum := sum_add_sum_compl R K
      omega
    obtain ⟨i,inside,hi⟩ := ex
    apply root_cut base inside (fun e => by subst i; omega) small
    intro u hu v e
    obtain ⟨miss,alt⟩ := sep u hu v e
    have ne := mt mem_singleton.mpr miss
    exact ⟨ne,alt.imp_right fun h => h.resolve_left (full v ne).ne'⟩
  obtain ⟨D,E,F,g,t⟩ := tally flow
  have eq : F = pile r 2 := by
    have sum : (∑ z ∈ ({r} : Finset V),F z) = 2 := by
      rw [← t.total]
      exact sum_subset (subset_univ _) fun z _ hz => t.dest z hz
    rw [sum_singleton] at sum
    ext z
    by_cases e : z = r
    · simp [pile,e,sum]
    simpa [pile,e] using t.dest z (by simp [e])
  have move := t.route
  rw [eq] at move
  refine (Produces.of_le ?_).trans move
  intro z
  have le : D z ≤ K z := t.stock z
  simp only [Pi.add_apply]
  omega

end Pebbling
#print axioms Pebbling.full_relay
