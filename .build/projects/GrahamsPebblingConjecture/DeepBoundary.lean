import RelayBoundary
import ReachableDonor
import ChainExact
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {p : ℕ}

def DeepConnected (G : SimpleGraph V) (r : V) (k : ℕ) :=
  ∀ R B : Finset V, RootBoundary G r R B → (∃ i ∈ R, Deep G r i) → k ≤ B.card

theorem deep_boundary (ways : TwoLong G r)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (Q : Config V) (high : p < ceilingMass Q) (bad : ¬ Produces G Q (pile r 2)) :
    ∃ C : Config V, Produces G Q C ∧ LongFailure G r p C ∧
      4 ≤ pairMass C ∧ pairMass C ≤ 5 ∧
      ∃ R B : Finset V, RootBoundary G r R B ∧ (∃ i ∈ R, Deep G r i) ∧
        2 ≤ B.card ∧ B.card < pairMass C ∧ (∑ i ∈ Rᶜ,C i/2) ≤ 1 := by
  have order := order_le_rooted_sufficient r base
  have eq : Fintype.card V = p := by
    by_contra ne
    exact bad (long_slack ways (by omega) base Q high)
  subst p
  obtain ⟨C,move,big,no,live⟩ := reachable_donor Q high bad
  have h : LongFailure G r (Fintype.card V) C := ⟨base,big,no,live⟩
  obtain ⟨R,B,cut,upper,out⟩ := relay_boundary h.root big no
  have count := RootTree.mass_decompose C
  have small := h.short ways
  have floor := h.floor
  have limit : ceilingMass C ≤ Fintype.card V+1 := by
    by_contra! large
    exact no (long_plus_one ways (fun D m => base D (by omega)) C large)
  have ex : ∃ i ∈ R, 2 ≤ C i := by
    by_contra! none
    have z : (∑ i ∈ R,C i/2) = 0 := sum_eq_zero fun i hi => by have := none i hi; omega
    have sum := sum_add_sum_compl R (fun i => C i/2)
    unfold pairMass at count
    omega
  obtain ⟨i,inside,ci⟩ := ex
  have lower : 2 ≤ B.card := by
    by_contra! lt
    exact root_cut base inside (h.deep ci).1 (by omega) cut.1
  obtain ⟨a,b,d,u,v⟩ := ways i (h.deep ci)
  obtain ⟨za,ar⟩ := h.vacant (by omega) ci u
  obtain ⟨zb,br⟩ := h.vacant (by omega) ci v
  have budget := empty_budget (le_refl _) big {a,b,r} (by
    intro z hz
    simp at hz
    rcases hz with e|e|e <;> subst z <;> first | exact za | exact zb | exact h.root)
  simp [d,ar.ne,br.ne] at budget
  exact ⟨C,move,h,by omega,by omega,R,B,cut,⟨i,inside,h.deep ci⟩,lower,upper,out⟩

theorem five_connected_odd (ways : TwoLong G r) (conn : DeepConnected G r 5)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (Q : Config V) (high : p < ceilingMass Q) : Produces G Q (pile r 2) := by
  by_contra bad
  obtain ⟨_,_,_,_,k,R,B,cut,deep,_,upper,_⟩ := deep_boundary ways base Q high bad
  have := conn R B cut deep
  omega

theorem connected_chain (ways : ∀ x, TwoLong G x) (conn : ∀ x, DeepConnected G x 5)
    (right : ∀ t, ∃ k, ExteriorChain k H t) (gp : Sufficient G p) :
    Sufficient (G □ H) (p * Fintype.card I) := by
  intro C large ⟨x,t⟩
  obtain ⟨_,h⟩ := right t
  rw [Nat.mul_comm] at large
  have b : ∀ D : Config V, p ≤ ∑ i,D i → Solvable G D x := fun D size => gp D size x
  exact h.product b (five_connected_odd (ways x) (conn x) b) C large
end Pebbling
#print axioms Pebbling.deep_boundary
#print axioms Pebbling.five_connected_odd
#print axioms Pebbling.connected_chain
