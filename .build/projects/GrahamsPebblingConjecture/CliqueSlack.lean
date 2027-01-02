import CliqueDefect
import TwoLongOne
import ChainExact

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {p : ℕ}

theorem prism_budget (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (T D : Config V) (eq : ceilingMass D = p+1)
    (total : 2*p+1 ≤ (∑ x,T x)+∑ x,D x) :
    Solvable (withClique G Bool) (prismStock T D) (r,false) := by
  by_contra bad
  have low := gathered_target_mass_of_unsolved (H := (⊤ : SimpleGraph Bool))
    r false p (prismStock T D) base bad
  have all : closed (⊤ : SimpleGraph Bool) false = univ := by
    ext i
    cases i <;> simp
  simp [gatheredWithStock,gathered,all,prismStock,sum_add_distrib] at low
  have h := RootTree.mass_decompose D
  unfold pairMass at h
  omega

theorem long_clique (ways : TwoLong G r)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (C : Config (V × I)) (t : I) (size : Fintype.card I*p+1 ≤ ∑ z,C z) :
    Solvable (withClique G I) C (r,t) := by
  have order := order_le_rooted_sufficient r base
  exact clique_defect_one base (long_slack ways (by omega)
    (fun D h => base D (by omega))) (prism_budget base) C t size

theorem long_chain (ways : ∀ x, TwoLong G x)
    (right : ∀ t, ∃ k, ExteriorChain k H t)
    (gp : Sufficient G p) :
    Sufficient (G □ H) (max p (Fintype.card V+1) * Fintype.card I) := by
  intro C large ⟨x,t⟩
  obtain ⟨_,h⟩ := right t
  rw [Nat.mul_comm] at large
  have b : ∀ D : Config V, max p (Fintype.card V+1) ≤ ∑ i,D i → Solvable G D x :=
    fun D size => gp D ((le_max_left _ _).trans size) x
  exact h.product b (long_slack (ways x) (by omega) b) C large

end Pebbling
#print axioms Pebbling.prism_budget
#print axioms Pebbling.long_clique
#print axioms Pebbling.long_chain
