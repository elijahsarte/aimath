import GatePrune
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r : V} {p : ℕ} {C : Config V}

theorem spare_gate (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (X : Finset V) (out : r ∉ X) (reach : ∀ i, 2 ≤ C i → ∀ u ∈ X, G.Adj i u)
    (many : pairMass C < X.card) (size : p ≤ ∑ z,C z) :
    ∃ u ∈ X, ∃ B : Config V, B ≤ C ∧ B u = 0 ∧ Solvable G B r := by
  obtain ⟨A,le,tree⟩ := assembly_iff_solvable.mpr (base C size)
  obtain ⟨B,sub,win,cost⟩ := tree.gate_prune X (fun i hi => reach i (hi.trans (le i)))
  have cap : pairMass A ≤ pairMass C := sum_le_sum fun i _ => Nat.div_le_div_right (le i)
  simp [out] at cost
  have ex : ∃ u ∈ X, B u = 0 := by
    by_contra! pos
    have low := sum_le_sum (s := X) (f := fun _ => 1) (g := B) fun i hi =>
      Nat.pos_of_ne_zero (pos i hi)
    simp at low
    omega
  obtain ⟨u,hu,h⟩ := ex
  exact ⟨u,hu,B,sub.trans le,h,win⟩

theorem three_gates (h : LongFailure G r p C) (five : pairMass C = 5)
    (X : Finset V) (many : 3 ≤ X.card)
    (reach : ∀ i, 2 ≤ C i → ∀ u ∈ X, G.Adj i u)
    (last : ∀ u ∈ X, ∃ a, LastTwo G r u a) : False := by
  have high : 3 ≤ ∑ z,C z/2 := by unfold pairMass at five; omega
  obtain ⟨U,sub,count⟩ := subconfig_of_size (fun z => C z/2) 3 high
  let D := C-(U+U)
  have point (z) : D z + (U z+U z) = C z := by
    have hz : U z ≤ C z/2 := sub z
    exact Nat.sub_add_cancel (by simp only [Pi.add_apply]; omega)
  have eq := sum_congr (s₁ := univ) rfl fun z _ => point z
  rw [sum_add_distrib,sum_add_distrib,count] at eq
  change (∑ z,D z)+(3+3) = ∑ z,C z at eq
  have cap : pairMass D + 3 = pairMass C := by
    unfold pairMass
    rw [← count,← sum_add_distrib]
    exact sum_congr rfl fun z _ => by have := point z; omega
  have big := h.big
  have mass := RootTree.mass_decompose C
  have any : ∃ i, 0 < U i := by
    by_contra! no
    have zero := sum_eq_zero (s := univ) (f := U) fun i _ => Nat.eq_zero_of_le_zero (no i)
    omega
  obtain ⟨i,hi⟩ := any
  have ci : 2 ≤ C i := by have := point i; omega
  have out : r ∉ X := fun hr => (h.deep ci).2.1 (reach i ci r hr)
  obtain ⟨x,hx,B,le,zero,win⟩ := spare_gate (C := D) h.base X out
    (fun z hz => reach z (by have := point z; omega)) (by omega) (by omega)
  obtain ⟨a,w⟩ := last x hx
  have live : 0 < D x := by
    have pos := h.live i ci x (reach i ci x hx)
    have := point x
    by_contra! no
    exact (reach x (by omega) x hx).ne rfl
  have ship := wave_send (U := U) (x := x) (G := G)
    (fun z hz => reach z (by have := point z; omega) x hx)
  rw [count] at ship
  have pay := (Produces.of_le (le_refl (pile x 1))).add ship
  rw [RootTree.join_pile] at pay
  have both := win.add (pay.trans (wave_four w))
  rw [RootTree.join_pile] at both
  apply h.fail
  refine (Produces.of_le ?_).trans both
  rw [← add_assoc]
  intro z
  exact (Nat.add_le_add_right (add_spare le zero live z) _).trans (point z).le
end Pebbling
#print axioms Pebbling.spare_gate
#print axioms Pebbling.three_gates
