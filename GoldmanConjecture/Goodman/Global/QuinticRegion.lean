module

public import Goodman.Global.ThreeExteriorRoots

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The R16 third coefficient estimate suffices whenever the second initial
    coefficient dominates the first. This completes the quintic case on
    that region, but makes no claim about the complementary region. -/
theorem bivalent_quintic_goodman_balanced (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hbalance : ‖P.coeff 1‖ ≤ ‖P.coeff 2‖) :
    ∀ n, 2 < n → ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  intro n hn
  by_cases h : n = 3
  · subst n
    have h3 := (bivalent_quintic_three_exterior P hd h0 hv).1
    have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
      norm_num [bound, D, Finset.sum_range_succ, Nat.factorial]
    rw [he]
    linarith only [h3, hbalance]
  · exact bivalent_quintic_goodman_from_four P hd h0 hv n (by omega)

end Goodman
end
end
