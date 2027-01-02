# BlochFresh 01 — clean-room paper-based restart

This directory is newly authored and contains no earlier BlochWork code. It uses Lean v4.37.0-rc1 and mathlib v4.37.0-rc1. No `axiom`, `sorry`, or `admit` declarations are supplied. External mathematical results appear as explicit theorem arguments. A successful build checks deductions from those arguments; it does NOT independently prove the assumptions, even when `#print axioms` lists only standard Lean axioms. Lean was not available in the authoring environment; no successful build is claimed.

## Mathematical status

* Classical B is the supremum of universally guaranteed schlicht radii, using holomorphic right inverses on target disks, not mere image containment.
* Published lower: Wikström, sqrt(3)/4+0.0153 (arXiv:2608.17660, theorem 1.1). The stronger exact expression is retained. The outward decimal lower endpoint 0.448312701892 is weaker by less than 1e-12.
* Published upper: Zhang, B < 0.471861652113 (arXiv:2610.16808v1, proposition 8.4).
* Conservative new deduction, relative to paper inputs: B < 0.471861652024.
* Refined new deduction, relative to paper inputs: B < 0.471861651863.
* No numerical improvement of the global lower bound is claimed. No independent formal proof of either literature input has yet been completed. The new upper derivations rely on the correctness of Zhang's preprint, including its global inverse-branch estimate and validated numerical coefficient; they are not independent verification of it.

## Sources and decisions

- Chen and Gauthier, On Bloch's constant (1996), doi:10.1007/BF02787110, lemmas 1–3 and theorem: normalized derivative, Schwarz–Pick, radial integral; published sqrt(3)/4+0.0002. The supplied PDF was inspected. The other supplied PDF, Baernstein and Vinson, Local Minimality Results Related to the Bloch and Landau Constants (1998), doi:10.1007/978-1-4612-0605-7_7, provides local variation context, not a global optimality theorem.
- Wikström, https://arxiv.org/abs/2608.17660, §3, §5, §7, §8, §9: nonnegative dual multipliers, moment inequality, variable radius, strict interval cover. Data and original external verifier at https://zenodo.org/records/21975862. The near branch gain 0.015304 is published, not new; the away branch must cover all sectors before promoting a better global lower endpoint. The generic finite-margin lemma identifies what must be extracted from the complete verified cover.
- Zhang, https://arxiv.org/pdf/2610.16808, equations (8.2)–(8.4), Proposition 8.2 and its proof (printed p.25), Lemma 8.3, Proposition 8.4 (printed p.29). The compact-cylinder family is essential; do not transfer the estimate to the single lifted cylinder from the qualitative argument.

## Upper proof derivation (paper-relative)

For positive admissible t, let q be the coefficient in Lemma 8.3, with q <= -337/10^6. Equation (8.2) and the nonnegative energy in (8.3) give log(b(f_t)/AG) <= I(t)+log(1+3t²/4+9t⁴/16)/2. The latter log term is <= 3t²/8+9t⁴/32. Proposition 8.2 gives I(t) <= tq+9t². Taking t=18/10^6 proves the conservative result. Independently, the actual intermediate estimates in the proof of Proposition 8.2 give

I(t) <= tq+(18/5+1/16+log(50)+(1/2+8010t)log(2))t².

Instead of replacing t by 10^-4 in the cubic term, use t=199/10^7 and the rational inequalities log(50)<=3.93, log(2)<=0.695. These follow from (1+x/m)^m <= exp(x), with m=512 and 256. The combined bound is log(b(f_t)/AG)<=-3369605949/10^18. The estimate exp(-d)<=1/(1+d) and AG<=0.47186165345268178488 (paper p.29) give the refined upper endpoint. `check_scalar.py` independently checks every rational inequality in this step, not the analytic paper premises. All steps are strictly stronger than the paper's rounded upper endpoint, given its inputs.

## Independent build modules

- `Core`: normalized functions, schlicht disks, global bound soundness.
- `Baseline`: exact paper benchmarks and nonregression; external literature premises explicit.
- `UpperConservative`: uses only the coarser proposition, separately buildable.
- `UpperScalar`, `UpperBridge`: refined remainder, shape logarithm, rational exponent bounds, global witness transfer.
- `Lower`: near moment minimization, LP multiplier inequality, finite positive margins, global case split. No false promotion of a regional lower estimate.
- `BlochFresh.lean`: audit of theorem dependencies.

## Lower next experiments

Use the author's *published* data (not earlier project code) to independently rerun the 24 away sectors at gain 0.015301. Keep a fresh checkpoint directory; a completed checkpoint is not a replay certificate (paper §8). The published near branch has room for this target. If even one sector fails, keep Wikström's 0.0153. Then search coefficient-dependent r1 and eta jointly, preserving pointwise positivity, center placement, and uniform coverage. To check in Lean, export exact outward-rounded witness data and cover boxes and instantiate the LP/finite-margin lemmas; this is not implemented yet. Do not promote this proposed target based on a floating-point search or positive near margin. See the author's source archive for the verified command and dependencies.

## Build

From this new directory, run `lake update`, `lake exe cache get`, and `lake build`. You can independently check modules using `lake build +BlochFresh.UpperConservative`, `lake build +BlochFresh.UpperBridge`, `lake build +BlochFresh.Lower`. Optionally `python check_scalar.py` for an independent exact-arithmetic cross-check. Build errors must be fixed before saying that Lean checked anything.
