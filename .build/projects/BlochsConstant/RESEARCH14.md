# Revision 14 — Rotational energy averaging and weighted punctures

## Verification of revision 13c
The dashboard log supplied on December 2 reports `lake build` exit 0, 18,359 jobs, both new modules built, no warnings or errors, and `REPORT EXIT CODE: None`. The uploaded log passes the registered-axiom audit. All 34 archived Lean modules are reachable from the root imports (including six modules without printed replay diagnostics). All archive hashes, the two rational external certificates, and the revision 10/12/13 exact arithmetic were checked locally. This is not evidence that the dashboard independently checked every on-disk source hash. Use `python -X utf8 verify_build.py` as its build command, in the active project root, instead of bare `lake build`. That command itself builds incrementally, validates inventory, hashes, and axioms, runs exact checks, and prints the bounds only after success. Do not configure a second redundant full build. The ZIP installer also invokes it by default.

## Upper: halve the quadratic term through symmetry
Retain the entire signed-shear construction of RESEARCH13.md, with a new parameter t=279/1000000. The new observation is a rotational average for the quadratic Green contribution, not a smaller decimal enclosure of the same expression. Use the normalization and threefold symmetry of Zhang's Ahlfors–Grunsky developing map (arXiv:2610.16808v1, §§3,8.3) centered at the equilateral face. If ω=exp(2πi/3), the identity F(ωz)=w_*+ω(F(z)-w_*) on that face extends analytically to the disk. Consequently F'(ωz)=F'(z). The rotation Q(z) of the phase of F' is invariant under z→ωz at regular points. The finitely or countably many critical points have area zero and can be ignored in integration.

Write u(z)=Q(z) grad(-log|z|). Its squared norm is 1/|z|², and u(ω^k z) is u(z) rotated by 2πk/3. For any real vector u, the sum of its three squared horizontal projections under those rotations equals (3/2)|u|². Since the annulus A={1/5<|z|<1} is invariant under rotation, change variables to get ∫_A u_x² dA=(1/2)∫_A |u|² dA=π log 5. The shear indicator s of revision 13 vanishes on |z|≤1/5, and s²≤1. No rotational invariance of s is assumed. Therefore

    J=(1/(2π))∫ s² u_x² dA ≤ (1/2) log 5.

The first variation and shape penalty are unchanged. Using the revision 13 log(5)≤5/3 theorem, E≥0, and the same shape bound,

    log(cap/AG) ≤ -(674/10^6)t + (5/6+3/8)t² + (9/32)t⁴
                 < -93988/10^12.

With the existing published gamma enclosure and exp(-D)≤1/(1+D), exact arithmetic gives cap < 0.471861609104. This is a prospective bound, dependent on the entire external signed-shear construction and the rotational averaging argument; it is NOT an independently Lean-proved analytic result. The new bridge is deliberately registered as a research hypothesis to prevent treating the new construction as an established published theorem. Revision 13 remains intact. The scalar implication is proved in SignedShear14.lean, awaiting actual kernel checking.

## Lower: weighted puncture groups rather than a single worst radius
Use the pointwise product in RESEARCH13.md (Solynin's hyperbolic-metric inequality, Kraus–Roth arXiv:1603.06818). For a disjoint finite partition s,t of a set covering every critical point in the disk of radius R, with radial lower floors d,e respectively, the universal cover derivative satisfies |T'(0)|≥R p(d/R)^|s| p(e/R)^|t|. Replacing p by its four-term rational lower bound from revision 13 preserves the inequality, since each factor is positive. Composing with f and applying the locally univalent Bloch lower bound proves the corresponding schlicht-radius guarantee for every radius strictly below 0.51 times that derivative lower bound. This chart is imported with its classical justification, not an assumed global Bloch bound.

Exact rational arithmetic for all smaller group counts gives the following exclusions for normalized functions with radius cap 0.455:
* R=.99, at most two critical points with floor .577 and at most one with floor .8, witness radius .4551.
* R=.99, at most two critical points with floor .577 and at most two with floor .85, witness radius .45501.
For Bloch-normalized f, Bonk's critical-free disk supplies the first floor .577. If a candidate has exactly three critical points in |z|<.99, then all must lie at modulus less than .8. If it has at most four, then at least three must lie at modulus less than .85. This does not rule out configurations with many critical points or establish a global lower-bound improvement. WeightedPunctures14.lean implements the general chart reduction and both exact exclusion deductions.

## Limits
No local Lean or Lake executable; new Lean files have not yet been kernel checked. The numerical endpoint change is small and does not solve the global lower-bound problem. The two new modules and root import are the only Lean changes; preserve cached artifacts. Existing verified revision-13 statements and exact certificates are unchanged. Do not promote the revision-14 endpoint without the new build and review of the external analytic bridge.
