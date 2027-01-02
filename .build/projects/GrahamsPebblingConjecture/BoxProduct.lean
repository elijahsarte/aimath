import PrismCenter
import BoxRoutes

namespace Pebbling.Box
open SimpleGraph

variable {G : SimpleGraph (Fin 8)} {I : Type*} [Fintype I] [DecidableEq I]

theorem universal_root
    (base : ∀ r : Fin 8, ∀ C : Stock, 8 ≤ ∑ x, C x → Solvable G C r)
    (seeds : ∀ r : Fin 8, ∀ u : Stock, (∑ x, u x) = 9 → ¬ Produces G (oddCore u) (pile r 2) →
      (∑ x, oddCore u x) = 13 ∧ ∀ z, Solvable (withClique G Bool)
        (prismStock 0 (oddCore u) + pile z 1) (r,false))
    {H : SimpleGraph I} (t : I) (center : ∀ i, i ≠ t → H.Adj i t)
    (C : Config (Fin 8 × I)) (large : 8 * Fintype.card I ≤ ∑ x, C x) (r : Fin 8) :
    Solvable (G □ H) C (r,t) := by
  refine odd_core_seed_center (d := 0) (r := r) (G := G)
    (fun D h => base r D (by simpa using h)) ?_ C t center ?_
  · intro u h fail T E enough
    obtain ⟨weight,allSeeds⟩ := seeds r u (by simpa using h) fail
    rw [weight,Fintype.card_fin] at enough
    have pos : ∃ z, 0 < prismStock T E z := by
      by_contra! no
      have et : T = 0 := funext fun x => Nat.eq_zero_of_le_zero (no (x,false))
      have ee : E = 0 := funext fun x => Nat.eq_zero_of_le_zero (no (x,true))
      simp [et,ee] at enough
    obtain ⟨z,hz⟩ := pos
    apply Produces.trans _ (allSeeds z)
    apply Produces.of_le
    have stock : pile z 1 ≤ prismStock T E := by
      intro x
      by_cases eq : x = z <;> simp [pile,eq]
      exact hz
    intro x
    have hx := stock x
    cases x with
    | mk v b =>
      cases b <;> simp [prismStock] at hx ⊢ <;> omega
  · rw [Nat.mul_comm]
    simpa using large

end Pebbling.Box
#print axioms Pebbling.Box.universal_root
