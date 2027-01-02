# Revision 07: finite prototypes and weighted upper witnesses

Baseline 06c was verified by the user's Lean 4.37.0-rc1 build with zero errors/warnings, all reported axiom audits passing and no modules rebuilt. All 20 existing submodules are byte-identical here; only the root imports change.

## Lower track
- `CauchyCertificates.lean`: derive derivative and secant errors on a disk of radius s from uniform value error e on a concentric disk of radius t>s, giving e/(t-s). The proof uses Mathlib's Cauchy estimate and convex mean-value inequality. `isolation_from_value_error` discharges the derivative-error and secant-error inputs of the previously verified isolating-domain theorem. Prototype boundary, seed, derivative lower bound and secant lower bound remain explicit. `sampled_normalized_error` supplies a rigorous mesh-to-uniform bound.
- `FinitePrototypes.lean`: compactness of source and target closed disks gives finite nets. A normalized map is assigned a finite signature by quantizing its values on the source net. Choosing an actual normalized representative for each occupied signature gives a finite uniform cover of the normalized family on each fixed smaller disk, for any positive error tolerance. This is nonconstructive existence (not an enumerated, numerically certified global cover). The original contour method is not changed or removed.

## Upper track
- `WeightedUpper.lean`: normalize an arbitrary analytic map at any regular point, not necessarily a maximum. A raw global radius cap R and pointwise lower bound N on its weighted derivative give a normalized upper witness R/N. A power differential identity `(H')^n=A*P(H)` forces zeros of P to be completely ramified or omitted. The existing lattice geometry is reused for a raw radius cap, removing the prior requirement that the lattice map already be normalized. A combined theorem reduces an upper witness to analytic construction, lattice zero identities and a single pointwise normalization certificate. An actual competitive H has not been constructed; the variational energy and two-face approaches remain intact.

## Verification
New modules are candidates, not kernel-verified here: no Lean binary is available in the execution environment. No independently improved global endpoint is claimed. No new dependencies, no disabled linters, no admitted proofs. Incremental installer, strict gate, and mandatory literature-bounds report retained. Mathematical research should not proceed from these candidates until a clean build is returned.
