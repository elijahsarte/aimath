# Revision 06 — normalization and lattice geometry

Baseline: revision 05b, verified by the supplied Windows log: exit 0, zero warnings and errors, all 19 source hashes matched. The 18 existing submodules are byte-for-byte unchanged; root adds two imports.

## Lower track
`HyperbolicReduction.lean` implements the disk-chart derivative and weight identities, similarity transfer of inverse disks, attained weighted maximum recentering, and dilation to prove that a lower bound for the bounded-derivative normalized class implies the same lower bound for every normalized map. `guaranteed_of_restricted_cover` connects that reduction to a finite cover of the restricted class. Exhaustive coverage remains to be proved. Original contour principle and robust isolation are both retained.

## Upper track
`BarrierTriangles.lean` implements the weighted squared-distance identity, triangle covering bound, triangulation-to-witness promotion, real coordinates for a noncollinear lattice basis, and a lattice covering theorem based on integer floor coordinates and central reflection. The analytic premise that every lattice site is a complete ramification barrier (or omitted value) remains to be supplied for a normalized candidate. The two-torus geometry and variational energy approaches remain unchanged.

## Verification
This is a candidate implementation, not a kernel-verified revision. Lean is not available in the assistant execution environment. The strict build checker verifies hashes and all 21 source files, rejects compiler warnings, errors and unexpected reported axioms, and performs the full build. No new numerical global endpoints are claimed. No new dependency is needed for the two new files. The general polygonal argument principle remains a separate open formalization dependency; no approach is deleted or weakened to bypass it.
