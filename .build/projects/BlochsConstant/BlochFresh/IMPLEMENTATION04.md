# Structural research iteration 04

## Build diagnosis from the supplied Windows log
Seven independent module builds passed (Core, StructuralLower, StructuralUpper,
VariationalEnergy, AffineGeometry, Baseline, UpperConservative). Three independent
errors caused the other five builds to fail. The patch replaces strict derivative
continuity with ordinary derivative continuity; splits the logarithm certificate
into three 8th powers; and fixes the two addition-monotonicity operand orders.
All arithmetic checks and five previous contour tests execute successfully.

## Lower-bound implementation
`CompactDomain.lean`: proves existence of all roots in a target disk using a
compact source K, open interior U, boundary exclusion, and a nonzero derivative
on the possible target preimages. Local inverse theorem makes the image open;
compactness makes it relatively closed. Restricted injectivity gives unique
simple fibers, which the existing inverse theorem turns into a schlicht disk.
This is an independent alternative to the not-yet-formalized polygonal argument
principle; it does not claim to implement that principle.

`RobustIsolation.lean`: transfers a prototype's boundary exclusion, derivative
and secant separation to perturbed analytic functions. The derivative and secant
conditions are only imposed on prototype points mapping into the enlarged target
disk, not globally. This provides a sufficient certificate for an entire family
when the explicit perturbation inequalities are supplied.

## Upper-bound implementation
`BranchBarriers.lean`: a value with no regular preimage cannot belong to a disk
with a holomorphic right inverse. Proves a global radius cap if these values
form a covering net in the plane. The geometric branch-barrier net for a new
surface is still to be constructed; ordinary critical values need not be barriers.

`EnergyIntervals.lean`: retains coupled variational modes using verified lower
residual and upper stiffness endpoints. Nonnegative trial coefficients suffice
(sign changes can be absorbed into basis functions). The actual inequality
feeds into the existing energy-to-global-witness theorem. The test system's
coupled gain is 284/23; the sum of separately optimized contributions is 59/6.
No claim that these test coefficients describe the Zhang surface.

## Verification and limitations
`ResearchAudit04.lean` includes explicit identity-map and quadratic-barrier
regressions and standard-axiom reports. `structural_energy_check.py` verifies
exact rational interval arithmetic, all 64 box corners and invalid inputs.
The Lean executable is not installed in the authoring container; new proofs
and fixes must be checked on the user's Lean 4.37.0-rc1 installation. No custom
axioms or admitted proofs are used. No global numerical gain is claimed. The
previous refined endpoint is still conditional on the cited analytic premises.
The Zhang GitHub repository could not be fetched in this turn, and is not
vendored or linked to the local proof objects. The upstream code remains a
separate next dependency, not an implicitly assumed verified bridge.
