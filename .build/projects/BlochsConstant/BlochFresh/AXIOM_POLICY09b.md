# Revision 09b: documented external mathematical facts and strict repair

The 09 build failed at two proof locations in ShiftedDiskCertificate and produced four linter diagnostics in FaceLocalUpper. The proofs were repaired without altering statements; no linter was disabled.

## Trust policy

- Standard Lean foundational axioms are allowed.
- Established classical/published mathematical results may be declared explicitly, with their exact statement, provenance, scope and dependency information recorded. They are trusted mathematical inputs, not independent kernel proofs of the literature.
- Externally checked mathematical data may be used with a registered checker. This release registers only the exact circle and seed inequalities for the existing degree-29 regional prototype; the independent Python rational checker runs after successful Lake compilation and before the gate passes. Its argument uses four rational parametrizations of the circle, arc speed bounds, polynomial Lipschitz bounds, and rational squared-norm comparisons. The checker and its helper are hash-registered. Its output is not a Lean proof of those facts.
- Research hypotheses may be used explicitly and tracked as conditional; they cannot be used to report unconditional improvements. Unregistered assumptions require documentation before the gate accepts them. The verifier is a project hygiene check, not an exhaustive axiom/declaration security audit. It does not establish the truth of a registry entry just by reading it.
- Incomplete proofs, errors, and warnings still fail the gate. `sorryAx` is not a justified mathematical premise.

`BlochFresh.regional09_circle_data` is the only added external axiom. `relaxed_cell_46_external` uses it to remove the three circle/seed hypotheses from the existing regional theorem. The uniform approximation hypothesis remains. Neither a global cover nor an occupied coefficient cell is proved. No literature bounds are changed. No new mathematical search is undertaken during this repair; all older methods and hypotheses are retained.

Run the ZIP as Python with `--project` as before. The regional checker runs automatically; it is not necessary to run it a second time. Cache-preserving installation and a single Lake dependency-graph build are retained. Python tests exercise simulated builds, registry handling and checker invocation; actual Lean compilation requires the user's toolchain.
