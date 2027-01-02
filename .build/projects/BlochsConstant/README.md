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

## Dashboard build command (revision 14)
Set the active project build command to `python -X utf8 verify_build.py`, not `lake build`. The verifier runs a single incremental Lake build and performs the post-build report itself. A separate report command is not needed when the verifier is used; the dashboard may show `REPORT EXIT CODE: None` even though the verifier printed its full report. A raw `lake build` does not run the external exact certificates or bounds report.


Revision 15: see RESEARCH15.md for the three-axis signed-shear construction, exact rational face tests, and the critical-zero/coefficient coupling. New upper endpoint is explicitly a research candidate. Run `python -X utf8 verify_build.py` in the project root.

## Revision 16
See RESEARCH16.md. Normal build: `python -X utf8 verify_build.py`. Separate global lower target replay: `python -X utf8 lower_replay16.py --workers 3 --install-missing`. This does not automatically promote the new endpoint.

## Revision 17 research
See `RESEARCH17.md`. The new 69-row exact radial projection certificate is checked by `verify_build.py`. After the clean build, run `python -X utf8 lower_replay17.py --workers 3 --install-missing` to pursue the new universal lower target. The old sector cache is not reused at the new threshold. This is a separate computation, not part of every incremental Lean build.

### Revision 18

Independent direct joint-balanced-measure LP with nine exact parameter boxes and the antipodal boundary, plus exact shared interior-ray checks for 162 deformed wedges. See `RESEARCH18.md`. No new universal endpoint. Run normal `python -X utf8 verify_build.py`; the separate revision-17 away-sector replay remains necessary unless an alternative full angular cover is proved. Optional joint discovery does not overwrite bundled exact certificate data.

## Revision 19

`JointCover19.lean` combines a new 20-cell rectangle and 93 certified adaptive cells with the existing joint-measure remainder theorem. `RawShear19.lean` derives raw-to-normalized upper witness conditions. `wide_cover19.py` validates the exact partition and duals; `fast_dual19.py` uses rigorous integer rounding. Optional continuation after clean build: `python -X utf8 adaptive_cover19.py --budget 500 --rounds 5`. Results go to a separate discovery JSON; no new global bound is asserted automatically. See RESEARCH19.md.

## Revision 20

See RESEARCH20.md for the shortest-gap canonical reduction, exact 361-cell certificates, 31-rectangle Lean data, and raw-to-holomorphic chart transfer. After a clean build, optional discovery: `python -X utf8 adaptive_cover20.py --budget 500 --rounds 7 --workers 3`. The global interval is unchanged.

Revision 21 adds `CoefficientMoment21`, `CoverExtension21`, and `ShearGluing21`. The two coefficient exclusions and extra angular bands are regional only. The standard strict build gate verifies all registered numerical certificates; discovery remains a separate optional computation (`adaptive_cover21.py`). See RESEARCH21.md.

### Structural revision 22

See RESEARCH22.md. Fifteen exact affine minorants enlarge the low angular moment band to |nu2|<=.563 and certify nine joint coefficient boxes. Conservative resolved angular rectangle fraction: 78.95%. The remainder is explicit; no new global lower bound. Exact 27-face distortion bound and weak Green scalar reduction advance the upper proof without promoting its analytic hypothesis. Run the existing strict `python -X utf8 verify_build.py` build. Optional continuation after successful compilation: `python -X utf8 adaptive_cover22.py --budget 500 --rounds 7 --workers 3`. Discovery needs global scipy/numpy; existing caches and prior certificates are retained. New modules await actual Lean compilation.

Revision 23: see RESEARCH23.md. New exact angular curvature constants, 49 additional certified cells (83.72% conservative resolved area), and a combined primitive construction theorem. After the normal warning-free build, optional additional discovery: `python -X utf8 search23.py --budget 100 --workers 3`. The research endpoints remain conditional; no global improvement is claimed.

Revision 24: see RESEARCH24.md. New exact angular frontier extension, conditional larger-central-disk shear estimate. The strict build gate and established bounds report are unchanged.

## Revision 25

See RESEARCH25.md for adaptive angular bisection, a separate critical-point-cover approach combined into the global remainder theorem, and the central factor derivative/log identities. Run `python -X utf8 verify_build.py` normally. After the strict gate succeeds, optionally continue discovery with `python -X utf8 search25.py --budget 100 --workers 3 --depth 3`. Checkpoints are not automatically proof data.

### Revision 26

Stronger angular retries and adaptive subdivision certify 280 additional leaves, resolving 98.50% of the original angular parameter area. CriticalScales26 adds five independently verified variable-radius puncture configurations; GreenIntegrals26 connects integral-level comparison and central normalization. The global lower remainder and upper analytic realization remain open. See RESEARCH26.md. Optional discovery: `python search26.py --budget 100 --workers 3 --depth 4 --strong` after a clean build. Checkpoint output is discovery only; new data must be exported, checked and registered in a subsequent revision.

## Revision 27

See [RESEARCH27.md](RESEARCH27.md): 99.35% angular area resolved; individually weighted critical-point chart and integral-level residual energy. The global endpoints remain unchanged.

Revision 27b: see REPAIR27b.md. Only GreenTrial27 integral-linearity proof repaired. No new mathematical claims; rerun the strict build before further research.

### Structural revision 28

The exact final angular replay closes every remaining cell. See `RESEARCH28.md` and `cover28.py`. The proposed `global_lower28 : Guaranteed (448503/1000000)` is pending Lean compilation; the normal strict build runs all external checkers and requires its named dependency audit before reporting the improved lower bound. No unproved research hypothesis is used in that theorem. `TensorTrial28.lean` also develops the affine Green tensor trial-energy argument. The global upper construction remains incomplete. No additional dependency is required.

## Revision 29

See RESEARCH29.md. The complete revision-28 hybrid lower bound is preserved; the stronger lower candidate .4485055 requires the new named Lean theorem audit and exact full replay. The conditional upper candidate is .471861565876. No new dependencies; normal incremental verification is unchanged.

## Structural30 — odd-moment cover and central factor regularity
See RESEARCH30.md. The stronger lower candidate 0.448510 requires named Lean audit and full exact replay; earlier certified bounds remain available. CentralFactor30 and WeakTensor30 progress the independent upper construction; no new unconditional upper bound.

### Revision 31
Sharper odd coefficient tail and full closed cover at 0.448512 (pending named Lean audit and exact replay); classical Stoilow factor existence, raw face cap transfer, finite-chain secant gluing and updated distortion. See RESEARCH31.md.

## Revision 32

Complete selective refinement at 0.4485135, 1664 exact corners, and local Lipschitz / factor Green tensor deductions. See RESEARCH32.md; new Lean build pending.
