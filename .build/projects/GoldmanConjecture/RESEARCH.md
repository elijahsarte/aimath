# Research record — Revision 1

## Source map (five supplied papers)

1. A. W. Goodman, *On some determinants related to p-valent functions*, Trans. AMS 63 (1948), 175–192, DOI 10.1090/S0002-9947-1948-0023910-X. Section 2 defines the optimal coefficient envelope and equation (2.6); Section 3 obtains sharp candidate examples as polynomials in Koebe; Section 4 and Theorem 6 address restricted rational compositions. The unrestricted at-most-p convention is used here, not b1=1.
2. A. Lyzzaik and D. Styer, *Goodman's conjecture and the coefficients of univalent functions*, Proc. AMS 69 (1978), 111–114, DOI 10.1090/S0002-9939-1978-0460619-7. Theorems 1–2: transfer via unit triangular matrix and determinant entrywise bounds for polynomial compositions M(p); p=2,n=3 and p=3,n=4 cases follow using classical univalent estimates. The proof does not cover general p-valent functions.
3. A. Z. Grinshpan, *On an identity related to multivalent functions*, Proc. AMS 123 (1995), 1199–1205, DOI 10.1090/S0002-9939-1995-1242085-7. Eq. (9): weighted recurrence with exceptional boundary extensions (6)–(8); pp. 1201–1204 symbolic simplification. Three rational identities and recurrence uniqueness implemented, not yet the complete factorial-to-recurrence bridge.
4. A. Z. Grinshpan, *On the Goodman conjecture and related functions of several complex variables*, Algebra i Analiz 9 (1997), 198–204 (aa788.pdf). Theorems 1–2 and eq. (7): Vandermonde product of powers of normalized univalent maps. Section 5 suggests local variations, Stieltjes classes, and multivariate logarithmic exponentiation. None establishes unrestricted valence.
5. A. Z. Grinshpan, *Logarithmic geometry, exponentiation, and coefficient bounds in the theory of univalent functions and nonoverlapping domains*, Handbook of Complex Analysis (2002), ch. 10, §§6,11–13,18. Section 18 (printed pp.321–322) restates the full conjecture and proposes the multivariable Milin direction for compositions. Section 6 gives Grunsky conditions and area theorem background. Section 13 summarizes de Branges.

Additional literature leads: Livingston (1987), *The coefficients of univalent functions related to Goodman's conjecture*, https://doi.org/10.1112/jlms/s2-36.3.436 (abstract only; do not assert which cases proved without full text). Open problem indexes: https://openproofnetwork.org/problems/goodman-conjecture/ and https://github.com/google-deepmind/formal-conjectures/issues/3477. A recent claim concerning Avkhadiev–Wirths' generalized Goodman conjecture concerns a distinct meromorphic coefficient problem, not a solution to the 1948 multivalent conjecture.

## Exact target and invariant

For p≥1 and n>p, D(p,k,n)=2k(n+p)!/((p+k)!(p-k)!(n-p-1)!(n²-k²)). `Conjecture` quantifies f and its actual Taylor series, with no condition b1≠0. Distinct-preimage valence is sufficient as a formulation for nonconstant holomorphic maps: multiplicity counted at exceptional fibers is controlled by nearby regular fibers; this equivalence itself is not formalized. All analytic hypotheses are explicit. No conjecture is declared as a theorem or axiom.

## Track A: coefficient algebra and extremals

Odd interpolation L_k(x)=x/k ∏_{j≠k,1≤j≤p}(x²−j²)/(k²−j²). On 1,…,p it has Kronecker values. At n>p it equals (−1)^(p−k)D(p,k,n). The powers K^m have coefficients binom(n+m−1,2m−1); the resulting determinant is the same signed interpolation row. The exact tests verify these formulas over a finite range; Lean only proves node evaluations and rational subidentities at this revision. Next: prove factorial product cancellation, then equality of the determinant with odd interpolation and analytic univalence of K. Prove all p,n recurrence via boundary conventions and uniqueness, not finite tests.

The 1995 recurrence uses q=p−1: D(q,0,j)=0, D(q,q+1,j)=1 if j=q+1 and 0 otherwise, D(q,q+2,j)=−1 if j=q+2 and 0 otherwise. The negative boundary value is necessary; it is not a coefficient bound. The second difference identity holds in the interior; the first two initial values need separate proofs. Exact checks cover boundary cases.

## Track B: composition and multivariate logarithmic estimates

For P(φ) with φ(z)=z+c2 z²+c3 z³+..., the p×p lower triangular coefficient matrix is unit diagonal. The transfer row is [z^n] φ^m times its inverse. The entrywise norm criterion is algebraically sufficient and necessary when the initial coefficients range freely. At p=2,n=3, E1=c3−2c2², E2=2c2. The conditional row bounds follow from |c2|≤2 and |c3−c2²|≤1. At p=2,n=4, E1=c4−c2(2c3+c2²), E2=2c3+c2². One sufficient region is |c4|+|c2||2c3+c2²|≤16; it does NOT contain the Koebe extremal and is NOT asserted for all univalent functions. E2≤10 follows from |c3|≤3 and |c2|≤2. Need phase-sensitive bounds on E1, not separate absolute coefficient bounds. Example c2=2,c3=−3 satisfies individual Bieberbach inequalities but |c3−2c2²|=11; not asserted to come from a univalent function. This shows why separate bounds cannot prove the determinant estimates alone.

For general p,k consider Φ(z1,…,zr)=∏ φ(zi)^k ∏_{i<j}(φ(zj)−φ(zi)), with r=p−k+1. After division by ∏zi^k ∏(zj−zi), the nonvanishing analytic factor has logarithm k Σ log(φ(zi)/zi)+Σ log((φ(zj)−φ(zi))/(zj−zi)). A Milin-type bound must retain correlations between these logarithmic coefficients and the Vandermonde cancellation. Bounding every coefficient independently by Koebe and then using a triangle inequality can lose sharpness. Next: build finite log-series recurrences and isolate sharp coefficient functionals for p=2,3.

## Track C: unrestricted valence (primary open problem)

The determinant reduction in Track B is not enough. Do not assume every p-valent map is a polynomial composition or that such maps are dense/extremal. `GlobalTransfer` is an explicit sufficient target, not a proof: without a geometric theorem producing the bounded row it is just a rephrasing strategy. Investigate value-fiber geometry via divided differences: p+1 distinct points in the disk with a common image violate valence. For p=2 a direct first step is to force three preimages when the cubic coefficient dominates lower coefficients. For a genuine cubic polynomial, if |b3|>|b1|+|b2| then each root of b1+b2 z+b3 z² is inside the disk by an elementary norm estimate. If these two roots are distinct and nonzero, the cubic has three distinct zeros including 0, a contradiction. The Lean theorem is restricted to these explicit premises. Next: handle repeated roots by nearby regular fibers, and use contour/argument-principle or Rouché estimates to extend to series with controlled tails. No argument yet controls arbitrary tails at the conjectured sharp constant.

Alternative unrestricted bridge: develop area/valence inequalities (Goluzin) and prove a sharp majorant whose recurrence is the 1995 algebraic identity. The typical-real factorization used in the 1951 result cannot be assumed for arbitrary complex coefficients. Investigate generalizing via phase-dependent kernels; require an actual analytic valence theorem, not an assumed recurrence.

## Verification and research limits

Independent Python test suite: 2,600 exact rational comparisons among the candidate D, signed Lagrange formula, recurrence, and Koebe determinant (plus boundary and obstruction checks). This is evidence, not a general proof. Lean source has not been compiled in the delivery environment. The full conjecture, global p=2,n=3, analytic bridges, sharpness as a theorem of actual functions, and determinant inequalities beyond restricted cases are all outstanding. No newly certified unrestricted results.

## Revision 2 — module migration and regular-fiber research

The user build on Lean 4.37.0-rc1 failed in Core after the independent exact tests passed. The errors were noncomputable real division and the dependent real-valued bound; a module-system warning was also emitted. All local modules now use `module`/`public import`, and definitions in exposed public sections are noncomputable. Strong induction uses `Nat.strongRecOn`. A number of potentially fragile tactic invocations were made explicit. Warning detection, manifest integrity and axiom checks remain enabled.

### General degree-(p+1) polynomial route

For F(z)=Σ_{j=0}^{p+1} a_j z^j, suppose δ=|a_{p+1}|−Σ_{j=0}^p |a_j|>0. For any |w|<δ and any |z|≥1,

    |a_{p+1}| |z|^(p+1) > (Σ_{j=0}^p |a_j|+|w|)|z|^(p+1)
                         ≥ Σ_{j=0}^p |a_j| |z|^j+|w|.

Thus F(z) cannot equal w outside the disk. This is formalized at all p in `dominant_fiber_inside`. The subsequent theorem excludes any p+1 distinct roots of such a fiber under the at-most-p hypothesis, and `polynomial_bound_of_regular_fibers` derives the stronger leading-coefficient estimate assuming existence of arbitrarily small regular fibers. The proof is independent of polynomial composition with univalent functions. Mathematically, for a nonconstant polynomial of degree p+1, F' has finitely many zeros, hence finitely many critical values; choose w in the disk |w|<δ outside that finite set. The fundamental theorem of algebra gives p+1 roots counted with multiplicity, and none can repeat because w is not a critical value. This closes the ordinary mathematical polynomial argument, but the finite critical-value/FTA bridge is not yet implemented or certified in Lean. The polynomial statement still says nothing about the uncontrolled analytic tail. For general analytic f, the next route is to use a contour root-count argument on a subdisk when the tail is bounded, followed by an independent analytic estimate controlling that tail or bypassing it. Neither is assumed in the full conjecture.

### Extremal map

`koebe_injOn` proves injectivity of z/(1−z)^2 by the identity x(1−y)^2−y(1−x)^2=(x−y)(1−xy). Both denominators are nonzero in the disk, and |xy|<1. The proof uses no coefficient or analytic black boxes. `koebe_atMostValent` connects the extremal map to the core valence predicate. Next: prove analyticity, the power-series coefficients, and composition valence with polynomial degree, then connect the extremals to the sharp D formula.

### Verification status

Exact independent tests now check 2,600 original comparisons, 1,980 real rational regular-fiber exclusion samples, and 361 rational Koebe identity/injectivity samples (4,941 total). These are not Lean certificates. No Lean installation is present in this delivery environment; GitHub DNS resolution failed. User-side Lean verification is still required. No new unrestricted Goodman inequality is certified. This patch deliberately preserves the toolchain, Lake configuration, shared package cache and existing build directory. All nine original Lean files changed because of the module migration; future patches should alter only necessary modules.

## Revision 3 — regular fiber closure and cubic composition rows

Revision 2 user build: Core, Koebe, Interpolation and Cubic compiled without reported warnings. Weights compiled with three unnecessary tactic-sequencing warnings. Transfer had two errors caused by simplification of successor equality to i=j; RegularFiber had an addition inequality with reversed summands. Corrected these without disabling linters or weakening the statements. Unchanged sources and Lake configuration are not in the patch.

### Track C: remove the regular-fiber premise for finite polynomials

Given any nonconstant complex polynomial P, its derivative is nonzero. Its finite critical-value set is the image of the derivative roots under P. For any ε>0, a nonzero w in the ε disk avoiding the entire finite set can be constructed by choosing half of the minimum of ε and all nonzero forbidden moduli. Then P−w and P′ have no common zero. Over ℂ, this is equivalent to coprimality, hence separability of P−w. Its degree is unchanged; the fundamental theorem of algebra and separability yield exactly deg P distinct complex roots. Enumerate these by a bijection Fin(deg P) ≃ roots.toFinset. The new theorem `polynomial_leading_bound` combines this with the R02 root-localization lemma, proves the result for all degree ≤p+1 polynomials under the stated valence predicate, and needs no assumption about distinct zero roots or regular fibers. Its proof script is still uncompiled here. In particular, for a cubic polynomial with zero constant term and valence at most two, |a3|≤|a1|+|a2|. This is a stronger restricted inequality, not an improvement for arbitrary analytic functions.

The exact proof mechanism fails for an uncontrolled analytic tail: the degree-count theorem for a polynomial does not count roots of the original analytic function. The next genuinely global step is a root-persistence/argument-principle bridge. On |z|=r<1, if |a_{p+1}| r^(p+1) > Σ_{j=0}^p |a_j| r^j + sup_{|z|=r}|tail(z)| + |w|, Rouché yields p+1 roots counted with multiplicity. Avoid critical values locally to get distinct roots. Establishing an appropriate inequality on the tail, or a different winding argument that does not need it, is the difficult remaining research obligation. No such general inequality is claimed.

### Track B: cubic composition

Lyzzaik–Styer 1978, printed p.114: for φ=z+c2 z²+c3 z³+c4 z⁴+…, the p=3,n=4 rows are c4−5c2 c3+5c2³, 2c3−5c2², and 3c2. The bounds 14,14,6 follow from |c2|≤2, |c4|≤4, |c3−c2²|≤1, by regrouping the first row as c4−5c2(c3−c2²), and the second as 2(c3−c2²)−3c2². These are implemented as conditional lemmas; the analytic premises are not axioms and are not yet proved in this project. No claim that arbitrary p-valent functions are polynomial compositions.

### Verification

6,735 exact rational checks passed (4,941 from R02 plus 336 finite avoidance, 81 repeated-root perturbation, and 1,377 conditional composition row inequalities). The new root enumeration uses standard Mathlib algebraic-closure and separability APIs, not numerical tests. Local full verification attempted in offline mode; Lake unavailable; no kernel verification of R03. All new and corrected sources must be tested on the installed Lean 4.37.0-rc1. No new unrestricted result certified.

## Revision 5 — exact radial and finite-jet reductions (from user-supplied R04)

### Authoritative baseline

The uploaded Goodman.zip has manifest revision 4, 15 Lean sources and an expanded audit list. It contains the user's InterpolationWeights and KoebeSeries modules, plus changes to LowOrder, PolynomialFibers and other files. Preserve these byte-for-byte unless a reported Lean error justifies editing them. The included verification-build-log reports four allocation failures at import time, not mathematical elaboration failures. None of the four failed modules may be claimed kernel-verified from that log.

### Exact reduction without a loss in constants

For 0<r<1, f_r(z)=f(rz) is analytic and at most p-valent on |z|<1/r, and has coefficients r^j b_j. For each r, an estimate for the enlarged-disk class yields

    r^n |b_n| <= sum_{k=1}^p D(p,k,n) r^k |b_k|.

Both sides are continuous in r, so the inequality holds at r=1. Conversely the original conjecture implies its restriction to the enlarged-disk class. RadialReduction.lean formalizes this equivalence, preserving all of the original hypotheses. No density assumption about compositions of univalent maps is used. A strict counterexample also persists for some r<1. This is a global reduction, not a solution of the coefficient inequality.

### Finite Taylor jet and a concrete approximation route

FiniteJet.lean defines FiniteSeriesConjecture (all p-valent polynomial series, of unrestricted finite degree, not merely degree p+1) and FiniteJetBridge. The latter is a separate open Lean obligation. If this bridge is established, FiniteSeriesConjecture and the unrestricted conjecture are equivalent; the coefficient comparison uses exactly the jet through n and no estimate of a limiting error. The original conjecture implies the polynomial statement independently of the bridge.

The following classical argument gives a mathematical proof route for the bridge, pending formalization of the analytic steps. It is not a proof of the conjectured polynomial inequality.

1. Let f be analytic and at most p-valent on the disk of radius R>1. It is nonconstant: a constant map admits p+1 distinct preimages of its constant value in that disk. Choose 1<S<R. Taylor polynomials T_N of f converge uniformly on |z|<=S. For N>=n they have precisely the same Taylor coefficients through n.
2. Suppose infinitely many T_N are not at most p-valent on |z|<1. For a sequence of such N tending to infinity choose p+1 distinct points z_{N,i} in the unit disk having a common image w_N. Pass to a common subsequence so every z_{N,i} tends to a point z_i of the CLOSED unit disk (which is strictly inside |z|<S). Uniform convergence and continuity show w_N tends to w=f(z_i), the same for every i.
3. Group the limiting points into distinct centers c_1,...,c_s with group sizes q_j. Choose mutually disjoint small closed disks about the centers, inside |z|<S, such that f-w has no zero on their boundaries or elsewhere in each disk except its center. This uses the isolated-zeros theorem for the nonconstant analytic function f-w. For large N each disk contains at least q_j distinct zeros of T_N-w_N. The boundary minimum of |f-w| is strictly positive, and T_N-w_N converges uniformly there to f-w. Rouché gives multiplicity m_j of f-w at c_j at least q_j. Hence sum_j m_j >= p+1.
4. To contradict *distinct*-preimage valence, choose a nearby common value v such that each disk contains precisely m_j zeros of f-v, counting multiplicity, again by Rouché. Ensure v avoids the finitely many critical values in the chosen closed disks: f' is analytic, not identically zero, and has only finitely many zeros on their compact union inside the larger disk (isolated zeros + compactness). Choose v close to w outside this finite set. Every resulting root is simple, so there are at least p+1 distinct preimages of v in the larger disk, a contradiction.
5. Thus all sufficiently large Taylor truncations are at most p-valent on |z|<1. Picking N>=n proves the finite-jet bridge at the classical level, once the standard complex-analytic facts above are supplied. This avoids assuming density of polynomial compositions P(phi) of bounded degree.

Formalization priorities: uniform convergence of Taylor truncations on compact subdisks; compact subsequence selection for Fin(p+1)-tuples; local analytic zero orders and critical value finiteness; Rouché multiplicity conservation on disks. A web search found Rouché formalizations in external Lean libraries (Causalean and MathlibExt); their existence does not establish availability in the pinned Mathlib. No external theorem is silently assumed or imported into the compiled code. Implement the bridge with pinned-Mathlib theorems or an audited local proof of the needed Rouché result.

Once the bridge is Lean-proved, focus the unrestricted track on arbitrary-degree polynomial coefficient inequalities with a fixed p-valence constraint, rather than only the degree-(p+1) leading term. This remains a nontrivial open problem. The direct polynomial result of earlier revisions and the composition/determinant/Koebe sharpness tracks remain intact.

### Build and verification

The R04 failure is consistent with Windows commit/memory exhaustion during simultaneous Mathlib imports. Revision 5 sets LEAN_NUM_THREADS=1 by default and invokes Lake on one project module at a time in dependency order, then the existing full target and strict axiom audit. Lake traces preserve valid cached artifacts. This may increase invocation overhead but reduces peak simultaneous project elaborations. --parallel-build explicitly restores the original parallel build behavior. A single worker can still fail if available memory/commit is insufficient; no changes are made to the user's paging file or other programs. No Lean installation exists in the delivery environment; GitHub DNS resolution failed. Full kernel verification must be performed on the Windows host. The R05 exact regression adds radial scaling, strict violation persistence, and finite jet invariance tests; these are not Lean proofs or tests of multivalence of arbitrary coefficient vectors.

## Revision 6 — uniform Taylor approximation and exact geometric bottleneck

The supplied R05 build log confirms 13 preceding modules successfully built, with no warnings reported. In particular PolynomialFibers and KoebeSeries now build. The global audit did not run because RadialReduction failed at closure_Ioo: the pinned lemma expects unequal endpoints. Corrected the argument to `(0 : ℝ) ≠ 1`. This is the only change to an existing mathematical module.

### Uniform approximation on a larger disk

For a disk-series representation of f, choose 0<r<1 and S=(1+1/r)/2, so S>1 and rS<1. Define c_j=r^j b_j and T_N(z)=sum_{j<N} c_j z^j. The series at the single real point rS converges unconditionally. Since ℂ is finite-dimensional over ℝ, its norm series is summable. For every |z|≤S,

    |c_j z^j| = |b_j| (r|z|)^j ≤ |b_j| (rS)^j.

Mathlib's uniform-series majorant theorem gives uniform convergence of T_N to f(rz) on the entire closed S disk. This avoids needing to establish analytic continuation of the input Taylor series separately. Each T_N is entire and exactly represented by the truncated sequence, so for N>n all coefficients through n match the dilation. TaylorApproximation.lean supplies proof scripts for each step. Public API references consulted: Mathlib.Analysis.Normed.Group.FunctionSeries (tendstoUniformlyOn_tsum_nat), Mathlib.Analysis.Normed.Module.FiniteDimension (Summable.norm), and Mathlib.Topology.Algebra.InfiniteSum.Defs (hasSum_sum_of_ne_finset_zero). These are from published documentation; compatibility with the pinned version remains to be checked by Lean.

### Remaining geometric obligation

CompactValenceStability says that if g_N and f are analytic on the open S disk, S>1, g_N converges uniformly to f on the closed S disk, and f is at most p-valent on the open S disk, then g_N is eventually at most p-valent on the unit disk. It is a proposition, not an assumed theorem. Its mathematical justification is the compactness and clustered zero-order Rouché argument documented in R05. The enlarged disk is essential: e.g. z + (1/2+1/N)z² for N≥3 is noninjective on the unit disk, whereas the limit z+z²/2 is injective there. Its critical point is on the unit boundary; no larger-disk injectivity holds. The analogous issue for p+1 coinciding limiting points cannot be resolved by pointwise convergence alone. A direct next approach is to extract a subsequence of common-fiber tuples in the compact closed unit disk, identify multiplicity clusters, then use localized Rouché and critical-value avoidance. The published external Rouché implementations are not presumed available in pinned Mathlib.

The new theorem conjecture_of_compact_stability combines the above series work with the finite-series conjecture and this one geometric hypothesis. For each r choose a sufficiently high N>n after the eventual valence threshold. Apply the finite-series estimate to T_N, then pass r to 1 using radial_limit_bound. Thus no separate finite-jet bridge is needed on this route. Both the geometric stability theorem and arbitrary-degree polynomial Goodman inequality remain open in Lean. No new unrestricted estimate is claimed.

### Test and verification policy

The R06 exact tests add 780 uniform majorant samples and 351 exact finite Taylor representation comparisons. They do not certify geometric stability. No local Lean executable is available. Full compilation and the expanded audit still require the host. The sequential build strategy is preserved; no forced cleaning, dependency changes or unrelated edits.


## Revision 7 — polynomial fiber collision certificate without a full Rouché implementation

Host R06 log: 15 prior mathematics modules built successfully, including the exact radial and finite-jet reductions. TaylorApproximation failed on function-level equality (simp did not enter the partial applications), a reversed multiplication/division rewrite, and two deprecated conditional lemmas. R07 uses explicit funext equalities, simp of the concrete conditional, and a ring identity for r*S. No existing hypotheses are changed.

### Uniform division by an entire bad fiber

Take m=p+1 distinct preimages a_{N,i} in the unit disk for each polynomial approximant P_N, all mapping to w_N. Simultaneous polynomial division yields exactly

    P_N(z)-w_N = Q_N(z) product_i (z-a_{N,i}).

For a fixed radius t>1, the reverse triangle inequality gives |z-a_{N,i}| >= t-1 on |z|=t. If |P_N(z)-w_N| <= M there, the quotient Q_N is a polynomial and satisfies |Q_N(z)| <= M/(t-1)^m on the entire disk |z|<t by the maximum-modulus theorem. Consequently

    |P_N(z)-w_N| <= [M/(t-1)^m] product_i |z-a_{N,i}|.

The estimate has no inverse pairwise-separation term, so remains meaningful even when roots coalesce. The finite product of closed unit disks is compact; extract one common subsequence of all indexed roots. Under convergence of w_N to v and pointwise convergence of P_N to f, pass the estimate through the subsequence to obtain

    |f(z)-v| <= [M/(t-1)^m] product_i |z-c_i|.

Repeated entries of c must not be discarded. If q entries equal c*, the other factors are locally bounded, yielding |f(z)-v| <= constant*|z-c*|^q. For nonconstant analytic f this forces the analytic zero order at c* to be at least q, by the leading nonzero Taylor coefficient. Total multiplicity over the limiting centers is therefore at least m. The remaining analytic task is turning these local multiplicities into m distinct preimages of one nearby common value, e.g. via local analytic coordinates f(z)-v = h(z)^q with h'(c*) nonzero, or a local argument-principle result. Also still needed in Lean: obtaining the common-value convergence and uniform boundary bound directly from the uniform Taylor approximation, extracting a sequence of bad truncations, and wiring the certificate to the global reduction. The new file proves the polynomial and compact-limit components with explicit premises; it does not assume the final conclusion or claim CompactValenceStability is finished.

API references checked: Mathlib.Analysis.Complex.AbsMax (Complex.norm_le_of_forall_mem_frontier_norm_le), Mathlib.Analysis.Calculus.Deriv.Polynomial (Polynomial.differentiable), Mathlib.Topology.Sequences (IsCompact.tendsto_subseq), Mathlib.Topology.Compactness.Compact (isCompact_univ_pi), Mathlib.Topology.Algebra.Monoid (continuous_finsetProd), Mathlib.Topology.Order.OrderClosed (le_of_tendsto_of_tendsto). Documentation is upstream, not a kernel check of the pinned build. All new declarations are in the strict audit manifest. Exact rational tests validate the factor bounds on sample data only.

## Revision 8 — polynomial-specific stability and finite-series equivalence

The R07 host log confirms the 16 preceding mathematics modules built without reported warnings, including TaylorApproximation. CollisionFactors failed at the product inequality (MulLeftMono on the reals) and missing Topology scope for neighborhood notation. Replace the product lemma with Finset.prod_le_prod₀ and open Topology; the final error may be downstream.

Five new modules implement the following classical proof route, without a general Rouché theorem. LocalBranches uses a finite analytic zero order q, the nonvanishing analytic factor g, and a local analytic qth root of g/g(c) via complex power near 1. The coordinate h(z)=(z-c)(g(z)/g(c))^(1/q) satisfies h'(c)=1 and f(z)-v=g(c)h(z)^q locally. Local inversion and the separability of X^q-y for y nonzero supply q distinct preimages in any sufficiently small neighborhood for every sufficiently small nonzero perturbation. CollisionOrders bounds each cluster of limiting roots by a power of distance, then rules out analytic order smaller than cluster cardinality by cancelling the leading power on the punctured neighborhood and taking the limit. FiberMultiplicity chooses one common nonzero perturbation for finitely many pairwise disjoint neighborhoods and combines the root families using a finite sigma type. Their total cardinality cannot exceed p. CollisionContradiction groups the p+1 limiting roots by their distinct centers, rules out infinite analytic order via local constancy contradicting finite valence, and obtains a contradiction from the sum of the cluster counts. PolynomialStability extracts arbitrarily late bad polynomial fibers, bounds their common values by the uniform disk bound, passes to a convergent subsequence, and invokes the preceding collision contradiction. Applied to radial Taylor truncations on an intermediate enlarged disk, this yields a proposed Lean proof of `polynomial_series_iff_conjecture : FiniteSeriesConjecture ↔ Conjecture` without a separate stability premise. No claim that the finite-series coefficient conjecture itself is proved.

All nineteen new theorem scripts are added to the strict audit. The analytic order, complex power, local inverse and compactness API references were checked against upstream documentation, not compiled against pinned Mathlib. This delivery cannot claim Lean verification. Exact rational tests cover finite cluster partitions, product inequalities and special local power-coordinate models only. The next principal mathematical task is the arbitrary-degree polynomial Goodman coefficient inequality, alongside fixing any host compilation diagnostics.


## Revision 9 — exterior-fiber factorization and independent build tracks

The host R08 build confirms the first 17 mathematical modules compiled without warnings, including CollisionFactors. CollisionOrders failed at a nonexistent multiplication equivalence lemma and a downstream extra-goal error, and reported a haveI style warning. The replacement derives the product inequality explicitly, contradicts a reversed strict inequality by positive multiplication, and uses the ordinary local proof of NeBot. The remaining R08 modules have not been verified by the host.

### Arbitrary-degree polynomial track

For any at-most-p-valent polynomial P of degree d>0, each separable fiber P-w has d distinct roots in the complex plane. If S_in is the subset of roots with norm strictly less than 1, then card(S_in)<=p, since otherwise p+1 elements can be enumerated injectively as an inadmissible common fiber. Its complement E has cardinality at least d-p. Roots on the unit circle belong to E. The previously compiled regular-fiber theorem provides such a w of arbitrarily small norm for every nonconstant P. Consequently

    P(X)-w = Q(X) product_{a in E} (X-a), card(E)>=d-p, |a|>=1.

This is a necessary factorization constraint with no assumption of polynomial composition, no bound on d and no extra assumption on P besides nonconstancy and valence. For each exterior root and |z|<=1,

    1-|z| <= |1-z/a| <= 1+|z|,

and therefore the normalized exterior product is bounded below by (1-|z|)^card(E) and above by (1+|z|)^card(E). These are elementary radial bounds, not the sharp Goodman coefficients. The five Lean scripts are independent of the unfinished analytic multiplicity bridge and are registered for axiom audit. The constraint is necessary, not asserted sufficient for p-valence when checked at just one fiber. For the coefficient problem the difficult step is exploiting the simultaneous constraint as w varies, rather than treating the exterior factors in one fiber as unrelated free variables. No new unrestricted coefficient bound is asserted.

### Verification improvements

The memory-conservative verifier now records each failed target, continues independent targets, and skips targets whose direct imports failed or were blocked. After completing the available independent targets it exits unsuccessfully if any failed; final audit is never skipped to claim success. The R09 exact-arithmetic tests add 119 cardinality identities, 42 normalized factor inequalities and 448 product inequalities, for 12,981 total. They test the elementary arithmetic only, not analytic valence. Lake is unavailable in the local environment, so all R09 Lean scripts remain pending host verification.


## Revision 10 — rotational common fibers and local order

R09 host results: 18 mathematical modules compiled without reported warnings, including CollisionOrders. LocalBranches line 47 failed because the pointwise product function and explicit lambda in HasDerivAt were not matched by simp; use function extensionality (Mathlib Pi.mul_apply) and rewrite the function before simplifying the derivative. ExteriorFibers line 23 inferred Fin.val on the wrong Fin domain; make the projection domain explicit. FiberMultiplicity has the same code pattern and is corrected proactively. Its downstream modules and the final audit were blocked, not verified.

### Independent coefficient track
For m>p and 0<|u|<1, X^m-u has m distinct complex roots, all in the open unit disk: separability follows from the nonzero target and m>0, and every root has norm |u|^(1/m). Therefore an at-most-p-valent f cannot be constant on this complete fiber. In particular for f(z)=A(z^m)+z^k B(z^m), if B(u)=0 then all m roots have f(z)=A(u), a contradiction. Neither A nor B needs analyticity for this necessary condition. For 1<=k<m and B(u)=b+c*u with b nonzero, the inequality |c|>|b| implies u=-b/c is a nonzero interior zero. Hence |c|<=|b|. When A is analytic this bounds the coefficient of z^(m+k) by the coefficient of z^k, with no dependence on the degree of A. This is a restricted coefficient inequality, not the general Goodman conjecture. The intercept hypothesis is explicit; the zero-intercept case is not covered. For general B, the necessary zero-free condition alone is too weak to prove unrestricted coefficient inequalities. A possible next step is combining the constraints from several m and residue classes, rather than assuming all series have two residues.

The four independent theorem scripts are power_fiber_disk, rotational_fiber_obstruction, rotational_residue_nonzero, rotational_affine_bound. A fifth new theorem local_order_le_valence applies finite_orders_le_valence to the singleton Unit index, giving q<=p at any interior point of finite order q. It depends on the local branching proof and is not a replacement for the full approximation bridge. All five are registered in the audit.

Regression tests check rational polynomial remainders modulo X^m-u for explicit violating affine residue factors and unrelated choices of A. They do not certify any analytic theorem. No Lean executable or Lake is available in the delivery runtime. This patch requires the host build to establish the new declarations. No new unrestricted Goodman inequality is asserted.

## Revision 11 — arbitrary-degree exterior-root coefficient envelope

The R10 host log has 20 successful mathematical modules including ExteriorFibers and RotationalFibers. Only LocalBranches has a reported compilation error; the final three dependent mathematical modules and audit were blocked. The R10 function rewrite searched for `(fun x => x-c)*b`, while Lean had `(fun x => id x-c)*b`. R11 uses the documented eta-expanded derivative rule HasDerivAt.fun_mul with explicitly typed functions, plus a direct punctured-neighborhood difference quotient alternative. The latter uses `(h(z)-h(c))/(z-c)=b(z)` for z distinct from c and continuity of b, with b(c)=1. Both are ordinary proof tactics and neither assumes a derivative identity as an axiom.

The independent exterior-root track now keeps multiplicities via Multiset instead of only distinct roots. If B is a polynomial of degree d with every root a outside the open unit disk, factor B into its leading coefficient and d linear factors X-a. For any j, the coefficient satisfies |B_j| <= choose(d,j)*|B_0|. A proof by induction removes a single root a. Writing P_new=P*(X-a), the new constant term has norm |a|*|P_0|, while the coefficient at j+1 is P_j-a*P_(j+1). Triangle inequality, |a|>=1 and Pascal's identity yield the bound. Algebraic closure identifies the multiset product with B after scaling by its leading coefficient. This handles repeated roots on the boundary, not just regular fibers.

For f(z)=A(z^m)+z^k B(z^m), m>p, at-most-p valence, and B(0) nonzero, R10's compiled rotational obstruction implies that no root of B is interior. Thus every coefficient of B obeys the binomial envelope. For 1<=k<m and A analytic, |a_(k+m*j)| <= choose(d,j)*|a_k|. This is a finite-degree restricted coefficient inequality, not the sharp degree-independent Goodman bound; it does not extend to arbitrary residue combinations or general analytic B. The envelope is sharp for the exterior-root constraint alone (B=(X-1)^d), but not claimed sharp among the admissible multivalent f. New declarations: exterior_root_product_coeff, exterior_polynomial_coeff, rotational_polynomial_roots_exterior, rotational_polynomial_coeff. All four are audited. Exact Gaussian rational tests include repeated roots, non-real roots and roots on the unit circle; they check the inequality via squared norms. These do not establish Lean compilation. Upstream Mathlib documentation was consulted for fun_mul, slope, coefficient multiplication, and algebraically closed root factorization; pinned API compatibility still needs the host build.

## Revision 12 — all-polynomial finite-degree envelope

R11 host verification passed the 26,964 exact checks. LocalBranches compiled but its alternative difference quotient branch was unreachable, creating 20 warnings. R12 removes that branch, preserving the successful derivative proof. ResidueCoefficients failed only on the empty multiset successor coefficient; R12 explicitly identifies the empty product with 1 and applies the polynomial coefficient-of-one identity. The final audit and the dependent analytic bridge were blocked in R11, not certified.

Independent polynomial track: let P have degree d, nonzero derivative and at most p preimages in the open disk. For an arbitrarily small regular w choose exactly r=max(d-p,0) exterior roots of P-w, using the compiled exterior fiber count. Write P-w as Q times their linear factors; degree arithmetic gives deg Q<=p. Suppose M>=0 bounds all original coefficients a_0,...,a_p. The shifted polynomial's first p+1 coefficients are bounded by M+epsilon. For one factor P1=R(X-a), |a|>=1, the identities P1_0=-a R_0 and P1_(j+1)=R_j-a R_(j+1) imply |a||R_j| <= (j+1)M1 for every j<=p if |P1_j|<=M1. Thus every low quotient coefficient is bounded by (p+1)M1/|a|. Conversely, if all quotient coefficients are bounded by L, every coefficient of P1 is bounded by 2|a|L. Induct over the r exterior factors: the quotient of degree at most p has no higher coefficients, and each division/restoration pair costs at most 2(p+1), cancelling the root norm exactly. Hence |(P-w)_n| <= [2(p+1)]^r (M+epsilon). Since shifting by a constant leaves all positive-index coefficients unchanged and epsilon may be arbitrarily small, |a_n| <= [2(p+1)]^(max(d-p,0)) M for n>=1. With a_0=0 one may take M=max(|a_1|,...,|a_p|). Unlike the sparse residue envelope this applies to arbitrary polynomial coefficients; unlike Goodman it depends exponentially on d-p, so taking d to infinity cannot recover a degree-independent estimate. The mathematical goal is to exploit restrictions of ALL regular fibers rather than only the existence of a single exterior factorization.

New audited scripts: exterior_division_jet, exterior_multiply_envelope, exterior_factor_jet_envelope, polynomial_degree_envelope. Mathlib API names for natDegree_mul, natDegree_finsetProd_X_sub_C_eq_card and exists_subset_card_eq were checked against upstream documentation, not the pinned local compiler. Independent exact rational regressions comprise 35,532 division estimates and 24,633 factor-based coefficient envelope comparisons. They test algebraic inequalities, not multivalence or proof certification.

## Revision 13 — radius-weighted polynomial envelope

R12 host build: LocalBranches, FiberMultiplicity and ResidueCoefficients compiled without reported warnings; CollisionContradiction failed at the subtype sum conversion, DegreeEnvelope failed because `field_simp` already closed the goals at lines 101 and 157. Explicitly instantiate Finset.sum_coe_sort and use its symmetric equality in a calc; remove the redundant ring tactics. PolynomialStability and the aggregate audit were blocked.

Let 0<r<1 and W_j(P)=|P_j|r^j. If |a|>=1 and P=R(X-a), then W_j(R)|a|<= M/(1-r) whenever W_i(P)<=M for all i<=j: the successor recurrence bounds W_(j+1)(R)|a| by M+r W_j(R). The geometric majorant closes because M+r M/(1-r)=M/(1-r). In the other direction a global bound L for W_j(R) gives W_j(P)<=(1+r)L|a| by the triangle inequality. For s exterior factors and a quotient of degree <=p the root norms cancel in the induction, giving W_n(P)<=((1+r)/(1-r))^s M. Apply regular small fibers as in R12, and eliminate the constant shift by arbitrary epsilon to obtain the same bound for any nonconstant at-most-p-valent polynomial of degree d, s=max(d-p,0), n>0, M=max_{j<=p} W_j(P).

For s>=1, taking r=1/(2s+1) gives ((1+r)/(1-r))^s=(1+1/s)^s<e<3. Thus the mathematical corollary |a_n|<=3(2s+1)^n max_{j<=p}|a_j| is polynomial rather than exponential in s for fixed n. The Lean scripts formalize the weighted bound, not the separate optimized e corollary. This remains degree-dependent and does not imply Goodman, nor improve all R12 bounds simultaneously. The principal difficulty remains combining all fibers or eliminating degree dependence. Four new declarations are registered for audit.

## Revision 14 — coefficientwise exterior jet and limitation of single-fiber information

R13 host log: all 267,724 checks passed, 26 mathematical modules compiled without warnings including CollisionContradiction, DegreeEnvelope and WeightedEnvelope. PolynomialStability failed at line 98 (the inferred M was S instead of max 0 A+1); explicitly set `(t := t) (M := max 0 A+1)`. Replace deprecated push_neg at hn with push Not at hn. The audit remained blocked. The target polynomial_series_iff_conjecture is still unverified until the host builds and audits it.

Instead of bounding all initial coefficient norms by one maximum, define the prefix majorant (D b)_j = sum_{k=0}^j b_k, and the restore majorant (U b)_0=b_0, (U b)_{j+1}=b_j+b_{j+1}. Here D and U denote operators in this paragraph only, not Goodman's factorial weight D in Core. A factor P=R(X-a), |a|>=1, satisfies L|a||R_j| <= (D b)_j whenever L|P_j|<=b_j for j<=p and L>=0. Conversely L|P_j| <= (U c)_j whenever L|a||R_j|<=c_j for every j. Induct on the exterior root set while retaining scale L; at the base the remaining quotient has degree <=p, so truncate the majorant at p. This yields E(p,s,b)=U^s trunc_p D^s b. For s=max(deg P-p,0), apply the already compiled exterior regular-fiber constraints at arbitrarily small w, and use continuity in a common additive perturbation of the input jet to remove w. The result for n>0 is |P_n| <= E(p,s,|P_j|)_n. All these steps are implemented as candidate Lean scripts. The zero-degree exterior case s=0 is included.

For s>=1, an independent closed-form evaluation of E is sum_{j=0}^p |P_j| sum_{l=j}^p choose(s+l-j-1,l-j) choose(s,n-l), with choose(s,k)=0 if k<0 or k>s. Indeed D^s has generating function (1-z)^(-s), and U^s has generating function (1+z)^s. The closed form is documented and tested, not a separate Lean theorem yet. For normalized P_0=0, p=2, d=15, n=3, |P_1|=|P_2|=1, the bound is 247|P_1|+13|P_2|=260; R13 at r=1/27 gives approximately 51581, whereas Goodman predicts 9. For fixed n and p with a_0=0, the majorant grows at most polynomially in s of order n-1. This does not eliminate degree dependence and is not a new sharp general coefficient inequality.

A rigorous obstacle to relying on just the zero fiber is the family f_s(z)=z(1-z)^s. For every s>=0, its only zero in the open disk is 0, but its normalized coefficients are a_1=1, a_2=-s, so for s>2 it violates the univalent bound |a_2|<=2|a_1|. Such functions are not asserted univalent; in fact f_s'(z)=(1-z)^(s-1)(1-(s+1)z) for s>=1, with an interior critical point. The example shows zero-fiber exterior information alone cannot yield degree-independent univalent coefficient control. Lean formalizes the unique zero fiber; the coefficient and derivative formulas here are elementary paper computations and the coefficient obstruction is tested exactly. Exploit simultaneous fibers, not just one, in future work.

New audited declarations: jetPrefix_nonneg, scaled_exterior_division, scaled_exterior_restore, exterior_jet_envelope, jetEnvelope_continuous, polynomial_jet_envelope, single_zero_fiber_family. R14 exact tests: 28,728 coefficientwise envelope cases (each also compared with the closed form), 750 independent closed-form identities, 30 zero-fiber obstruction coefficient cases. Total 297,232 reported test cases. Full local verifier fails at missing Elan/Lake; no kernel verification or proof of the unrestricted conjecture is claimed.

## R15 — certified polynomial reduction and joint exterior-root cancellation

### Host verification of R14
The supplied 2026-12-03T04:14:48Z dashboard log reports all 30 Lean files compiled, all 297232 exact comparisons passed, 124 declarations audited using standard axioms only, final status PASS and build exit code 0. In particular `polynomial_series_iff_conjecture : FiniteSeriesConjecture ↔ Conjecture` is certified. This is a reduction, not the conjecture. The current certificate does not establish any new unrestricted Goodman inequality.

### Track 1: exact two-root elimination for degree p+2
Take a polynomial P of degree p+2 and at-most-p valence on the disk. For arbitrarily small regular values w, choose two distinct exterior roots a,c of P-w. Set x=1/a,y=1/c. Then |x|,|y|≤1 and x≠y. Let b_j be the coefficients of P-w. Define reversed Horner polynomials H_0(z)=b_0, H_{n+1}(z)=z H_n(z)+b_{n+1}. Define J_0=0, J_{n+1}=x J_n+H_n(y). The exact identity H_n(x)-H_n(y)=(x-y)J_n is established inductively without division; H_n(1/a)*a^n is the original power sum. Thus H_{p+2}(x)=H_{p+2}(y)=0, so J_{p+2}=0. Before bounding norms, eliminate the last two coefficients:

b_(p+1)=-x J_(p+1)-y H_p(y),
b_(p+2)=xy J_(p+1).

If u_j bounds |b_j| for j≤p, define M_p=∑_{j=0}^p u_j and W_p=∑_{j=0}^p(p+1-j)u_j. The recursive definitions `hornerMass` and `hornerMoment` give these same quantities by accumulating coefficient sums. The inequalities |H_p(y)|≤M_p, |J_(p+1)|≤W_p follow by triangle inequality only AFTER exact cancellation. Consequently |b_(p+1)|≤W_p+M_p, |b_(p+2)|≤W_p. Use u_j=|P.coeff j|+ε, choose |w|<ε, and use continuity of the majorants as ε→0. This gives, for degree p+2 and a_0=0:

|a_(p+1)| ≤ ∑_{j=1}^p (p+2-j)|a_j|,
|a_(p+2)| ≤ ∑_{j=1}^p (p+1-j)|a_j|.

For p=2, these are |a_3|≤3|a_1|+2|a_2| and |a_4|≤2|a_1|+|a_2|. The previous R14 majorant for degree four gave |a_3|≤5|a_1|+2|a_2|; the coefficient a_1 is improved by exact cancellation. Both inequalities imply the respective Goodman bounds 5|a_1|+4|a_2| and 16|a_1|+10|a_2|, in the degree-four class only. For higher n the coefficient vanishes. This is not asserted sharp, and does not control arbitrary degree. Generalizing joint cancellation to s roots leads to divided differences of higher order and hook-shaped Schur-polynomial weights; those weights still depend on s=d-p. Exploiting compatibility across different fiber values is necessary for degree-independent estimates.

### Track 2: direct algebraic formulation and forbidden factors
`PolynomialCoefficientConjecture` quantifies over polynomial P, p and n, with P.coeff 0=0, at-most-p valence, and the original Goodman bound. `polynomial_coefficients_iff_conjecture` uses R14 plus exact finite coefficient representation to remove all analytic/series premises from the residual problem. `polynomial_valence_iff_no_factor` states that for every w and injective tuple of p+1 interior points, there is no polynomial Q such that P-C w=(∏(X-C a_i))*Q. Both directions are constructive modulo classical choice and existing polynomial factorization. For fixed degree and p, the forbidden fiber constraints are finite polynomial equations/strict real inequalities in real and imaginary parts (|z_i|²<1 and |z_i-z_j|²>0). This suggests exact real-algebraic certificates or quantified feasibility as a future approach, not a proof of the residual conjecture. No quantitative approximation or numerical root counting is assumed.

### Delivery verification
New Lean declarations are unverified locally: no Lean, Elan, or Lake executable in delivery environment. All old mathematical files remain unchanged. 32,670 joint-root inequality checks, 245,700 exact Horner identity checks, 357 constructed common-fiber examples and four Goodman constants passed, in addition to previous tests (575,963 total). These checks cover rational exterior roots including boundary roots, not arbitrary complex or analytic behavior. The original R14 audited status is retained as a historical verified baseline, while R15 requires a new host audit.


## R16 — certified R14 baseline, R15 two-root compile, three-root cancellation

Host log 2026-12-03T04:45:29Z: all 575,963 exact checks passed. TwoExteriorRoots compiled without reported warnings, including `bivalent_quartic_goodman`. PolynomialCriterion errors: line 23 eval lambda beta redex, line 55 omega could not infer natural bound from untyped implication, line 111 eval lambda beta redex. Explicitly expose both evaluation forms and give the negated inequalities their proposition types. R15 aggregate axiom audit was blocked; the full audited baseline remains R14. No new unrestricted Goodman inequality is claimed.

### Three exterior roots

For P of degree p+3, choose three distinct exterior roots of an arbitrarily small regular fiber and take reciprocals x,y,z of norm <=1. Define K_n(x,y,z) recursively by K_0=0, K_(n+1)=xK_n+J_n(y,z), where J is the R15 first divided difference. The identity J_n(x,y)-J_n(x,z)=(y-z)K_n holds by induction. Since all three reversed Horner values vanish at n=p+3, both the first divided differences and K_(p+3) vanish. Let K=K_(p+1), J=J_(p+1)(y,z), H=H_p(z). Exact simultaneous elimination gives

b_(p+1) = -(x² K + (x+y)J + zH),
b_(p+2) = x²(y+z)K + (xy+xz+yz)J,
b_(p+3) = -xyz(xK+J).

For u_j >= |b_j|, set M=∑_{j=0}^p u_j, W=∑_{j=0}^p (p+1-j)u_j, V=∑_{j=0}^p choose(p+1-j,2)u_j. Then |H|<=M, |J|<=W, |K|<=V. Consequently |b_(p+1)|<=V+2W+M, |b_(p+2)|<=2V+3W, |b_(p+3)|<=V+W. The second moment is defined recursively in Lean, and continuity at ε=0 removes the regular-fiber perturbation. For p=2 with zero constant, these bounds are 6|a1|+3|a2|, 8|a1|+3|a2|, 3|a1|+|a2| respectively. The last two imply the Goodman weights (16,10) and (35,20); the first does not imply (5,4). General three-root elimination is still degree-restricted, and exploiting all fibers is necessary for an unrestricted result. The exact second-difference identity and recursive bounds are tested on rational polynomial factorizations, including boundary roots; these are not tests of arbitrary multivalence. Seven new theorem declarations are registered for axiom audit.

### Build optimization and verification

Normal path: one `lake build Goodman` with runtime thread count 2 by default, configurable through `--threads`. The previous repeated requests for cached dependencies are removed. Retry at runtime thread count 1 only on recognized resource errors, then sequential recovery if the resource error persists; ordinary proof errors do not trigger repeated builds. If all required axiom lines are in successful Lake output (including Lake's cached replay), validate them; otherwise do one direct audit. All reported warnings/errors on the successful build and any explicit audit still cause failure. A failed build cannot produce PASS. Snapshot project .olean timestamp/size changes and report total build wall time. This is a conservative runtime-thread setting, not a memory guarantee or measured speedup. The mock tests cover normal and explicit parallel invocation, ordinary failure, warning rejection, memory retries, explicit recovery, complete/missing/forbidden audit outputs. New exact cases: 21,600 three-root bounds, 75,960 elimination and second-difference identities, two Goodman constants. Total 673,525 exact arithmetic cases and 13 separate simulated verifier checks. Host R16 compilation and actual build performance are not yet verified.

## R17 — multiplicity-aware factor criterion and degree-independent sparse bound

R16 Windows result: 673,525 arithmetic cases and 13 simulated build-control checks passed. One incremental Lake request took 125.09 seconds (31 unchanged, one updated, one absent artifact). PolynomialCriterion compiled; ThreeExteriorRoots reported only two nested triangle inequality elaboration errors. Replace them with explicitly typed left-associated triangle inequality chains and linarith. Retain existing optimized build path. Full audited baseline remains R14, while R15 TwoExteriorRoots and R16 PolynomialCriterion have successful module compilation.

### Track 1: repeated factors across all fibers
For any at-most-p-valent polynomial, P-w cannot have p+1 interior linear factors even when nodes repeat. The proof scales a finite interior tuple by a radius r<1 containing all the nodes, producing normalized nodes c_i=a_i/r and analytic/valence radius 1/r>1. Compactness bounds the quotient on the original closed unit disk. Since |rz-a_i|=r|z-c_i|<=|z-c_i|, the resulting product domination is precisely the R13 collision certificate. The converse uses the R16 distinct-factor criterion. This removes injectivity from the exact all-fiber algebraic criterion, so collisions at critical values are included. A bivalent fiber with a double interior root and any further interior root is impossible, even if there are only two distinct points. This does not assert that testing finitely many selected fibers suffices for valence.

### Track 2: arbitrary-degree sparse leading bound
For a polynomial of degree n>p, at-most-p valence implies at-most-(n-1) valence by restricting any tuple. Applying the previously compiled regular-fiber leading estimate with n-1 gives |a_n|<=sum_{j=0}^{n-1}|a_j|. If a_0=0 and the entire intermediate tail a_(p+1),...,a_(n-1) vanishes, this is the degree-independent coefficient-specific estimate |a_n|<=sum_{j=1}^p |a_j|. This applies to arbitrarily high degrees but only to the sparse class, not the general conjecture. For a general polynomial the intermediate tail is uncontrolled by this argument.

### Track 3: balanced bivalent quintics
The R16 three-exterior estimates give |a3|<=6|a1|+3|a2|. When |a1|<=|a2| this implies the conjectured 5|a1|+4|a2| bound, and R16 already supplies n>=4. Thus all Goodman inequalities for degree-five bivalent polynomials in that coefficient region are implemented; the complementary region |a1|>|a2| remains open here. No unrestricted analytic coefficient estimate is claimed. All new Lean scripts await kernel checks; exact arithmetic samples check identities and dominance arguments, not general multivalence.

Delivery verification: 6,915 repeated-root derivative identities, 6,840 radial factor identities/majorants, 3,600 sparse dominance checks and 1,326 balanced coefficient comparisons passed, for 692,206 cumulative exact checks (18,681 new). All 13 simulated build-control/audit tests passed. Local full verifier stopped at missing Elan/Lake after Python tests; R17 is not Lean-certified. 36 Lean sources and 152 audit declarations are scheduled for host verification.

## R18 — constraints across centers and saturated fibers

R17 host build completed successfully in 79.08 seconds with 152 declarations audited and standard Lean axioms only. All prior modules are preserved. R18 continues three independent tracks.

### Saturated fiber
If P-C w=(X-C c)^p Q, c in the disk, and P is at most p-valent, Q cannot have any interior root: an extra root a would give the forbidden p+1 factor tuple (a,c,...,c) even if a=c. At c=0 this implies ||Q_j|| <= choose(deg Q,j)||Q_0||. For a polynomial with a_0=...=a_{p-1}=0 this becomes ||a_{p+j}|| <= choose(d-p,j)||a_p||. The result is degree-dependent and requires the initial zeros; it is not a general Goodman bound. Implementation also excludes a higher-order zero when a_p=0 for a nonzero polynomial.

### Simultaneous affine center constraints
For any center c and 0<r<=1-|c|, the map z -> P(c+r z)-P(c) is still at most p-valent. For degree five define b_k=r^k sum_{j=k}^5 choose(j,k)a_j c^{j-k}, 1<=k<=5, b_0=0. The certified R17 three-exterior inequalities therefore imply |b3|<=6|b1|+3|b2|, |b4|<=8|b1|+3|b2|, |b5|<=3|b1|+|b2| at every center. At a critical point b1=0 they simplify to |b3|<=3|b2|, |b4|<=3|b2|, |b5|<=|b2|. These are new necessary constraints on the original a's across all centers, not a solution to the remaining unbalanced region. They can be evaluated on candidate coefficient configurations and used to seek a contradiction. No claim that these inequalities alone are sufficient for valence.

### Rooted rotational obstruction and odd quintics
For f(z)=z^k B(z^m), k>0 and m>=p>0, a nonzero interior root of B creates m distinct nonzero preimages of zero plus the origin. This extends the earlier strict m>p criterion to equality for this class. If B(0)!=0, all polynomial roots of B are exterior, so |B_j|<=choose(deg B,j)|B_0|. In the odd bivalent quintic P=a1 z+a3 z^3+a5 z^5, the nonzero linear coefficient follows from the saturated origin result (otherwise a0=a1=a2=0 contradicts degree five). Take m=2, k=1, B=a1+a3 X+a5 X^2. Then |a3|<=2|a1|, which implies the Goodman n=3 inequality. R17 covers n>=4 already. The odd subfamily therefore has all target inequalities, pending R18 Lean compilation, not a claim about all quintics.

### Verification
New exact rational checks: 14580 shift identities, 324 critical factorization checks, 4868 saturated coefficient checks, 180 odd quintic identities (19952 total). These test algebraic identities or bounds on explicit root-generated inputs; they are not proof of general valence or kernel checking. Full local verifier ran and failed at missing Elan/Lake after all 712158 exact checks and 13 simulated build-flow checks passed. 12 new declarations are scheduled for audit (164 total), 39 Lean files. No new unrestricted sharp inequality certified. Build scheduler unchanged apart from status text and revision number.


## R19 — entire bivalent quintic region (candidate Lean proof)

R18 host log: 712158 exact cases and 13 simulated build checks passed. One incremental Lake request took 70.44 seconds; SaturatedFiber compiled without warnings, CenteredQuintic compiled with two linter messages from the same unnecessary `<;>` at line 98, and RootedRotational failed at line 80. Replace the sequencing with `;` and rewrite evaluation at zero using `Polynomial.coeff_zero_eq_eval_zero` rather than the mismatched `eval_zero` rewrite. Aggregate audit blocked, last fully audited baseline R17.

### Opposite-point saturation
Let P(z)=sum_{j=1}^5 a_j z^j be at-most-bivalent. Write A=|a1|, B=|a2|. Certified R17 gives |a3|<=6A+3B and |a5|<=3A+B. For any root t of a1+a3 t+a5 t^2=0 with |t|<1, take s^2=t. Then P(s)=P(-s)=w=t(a2+t a4), and
P(X)-w=(X-s)(X+s)Q(X),
Q=(a2+t a4)+(a3+t a5)X+a4 X^2+a5 X^3.
The repeated-factor criterion excludes every additional interior root of Q, including multiplicities when s=0. The exterior-root binomial envelope gives L=|a3+t a5|<=3U, C=|a4|<=3U, and |a5|<=U, where U=|a2+t a4|. Put T=|t|. Then U<=B+TC<=B+3TU, and A=TL by the quadratic equation. If T<=1/3, multiply L<=3U by 1-3T>=0, obtaining (1-3T)L<=3B, so L<=3A+3B. Therefore |a3|<=L+T|a5|<=4A+(10/3)B.

### Existence of a sufficiently small opposite-pair parameter
For general a!=0, b,c complex, choose x,y with x+y=-b and xy=ac using the quadratic formula (a square root of b^2-4ac). If |x|,|y|<=3|a|, then (3|a|-|x|)(3|a|-|y|)>=0 and hence |b|<=|x|+|y|<=3|a|+|c|/3. Contrapositively, if |b|>3|a|+|c|/3, choose v=x or y with |v|>3|a|; t=a/v satisfies |t|<1/3 and a+bt+ct^2=0. Apply this with a=a1,b=a3,c=a5. If a1=0, R17 gives |a3|<=3B. If the large-middle threshold is not met, |a3|<=3A+|a5|/3<=4A+B/3. Otherwise the small-root argument gives |a3|<=4A+(10/3)B. Thus all cases give the stronger uniform bound, which implies the Goodman bound 5A+4B. R17 already gives all n>=4. The new theorem `bivalent_quintic_goodman` consequently targets every n>2 for degree exactly five, without balanced or odd assumptions. This is not a claim of novelty in the literature or of solving unrestricted bivalence, and the Lean proof is not yet verified.

### Independent all-degree track
Given arbitrary p interior nodes a_i, not necessarily distinct, if P-w=prod_i(X-a_i)Q then Q has no interior roots by appending any such root to the forbidden p+1 factor tuple. Apply exterior_polynomial_coeff to Q. This generalizes the R18 coincident-center saturation to arbitrary saturated fibers and all polynomial degrees. The estimate retains dependence on deg Q; the general degree-independent sharp inequality remains open.

### Delivery verification
Exact arithmetic samples check identities and implications under explicit root/inequality assumptions, not global bivalence or Lean proof validity. Eight new theorem declarations are registered for audit.

R19 delivery: 80 quadratic small-root certificates, 2205 opposite-pair identities, 175 conditional third-coefficient bounds and 4590 saturated tuple identities passed (7050 new; 719208 cumulative). All 13 simulated build-flow checks passed. The full local verifier in offline mode failed at missing Lake after these checks; kernel verification remains pending. 41 Lean sources and 172 audit declarations.


## R20 — general opposite-pair constraints and sextic coefficients (candidate Lean proofs)

R19 host verification succeeded: 41 Lean sources, 172 declarations audited using only the standard axioms, 719208 counted exact-arithmetic cases, 13 build-control checks, 76.10 seconds for the single incremental Lake build. The full degree-five bivalent Goodman theorem and arbitrary saturated-tuple constraints are now certified. No certified mathematical module is altered in R20.

### Arbitrary-degree opposite-pair constraints
If P(s)=P(-s), s!=0, factor P(X)-P(s)=(X²-s²)Q by the two distinct roots. More generally suppose P-C(w)=(X²-C(t))Q, with |t|<1; even t=0 is a saturated pair counted with multiplicity. All Q roots are exterior for at-most-bivalent P. Write a_j=P.coeff j, q_j=Q.coeff j, e=deg Q, T=|t|, and C2=binom(e,2). The exact relations are a1=-t*q1 and a_(j+2)=q_j-t*q_(j+2). Exterior coefficient bounds give |q_j|<=binom(e,j)|q0| and |q0|<=|a2|+T|q2|. Thus if C2*T<=1, then (1-C2*T)|q_j|<=binom(e,j)|a2|. Taking j=1 and using T|q1|=|a1| removes the potentially zero denominator and gives |q1|<=C2|a1|+e|a2|. This generalizes R19 without a degree restriction. It remains conditional on the existence of a saturated opposite factor and on the indicated size of t.

### Sextic specialization
For degree six, p=2 and a0=0, the certified recursive jet envelope evaluated with four exterior factors gives candidate bounds |a4|<=28|a1|+6|a2|, |a5|<=17|a1|+4|a2|, |a6|<=4|a1|+|a2|. The last two imply Goodman for every n>=5 (higher coefficients vanish), while the fourth implies Goodman if |a2|>=3|a1|. For the third coefficient, if a1=0 use the saturated-origin bound; otherwise either |a3|<=6|a1|+|a5|/6, or the rescaled R19 quadratic localization gives a nonzero root |t|<1/6 of a1+a3*t+a5*t². The opposite-point fiber at s²=t produces Q of degree four. Then |q1|<=6|a1|+4|a2|, a3=q1-t*q3 and q3=a5. In every case |a3|<=6|a1|+4|a2|+|a5|/6. This is a degree-six bound retaining a5, not the conjectured sharp bound; it does not establish the third-coefficient Goodman inequality for general sextics.

### Independent degree-independent orbit-counting constraint
For an at-most-p-valent function f, if k distinct nonzero interior powered values u_i have all their m-th roots in a common value fiber of f, the root sets are pairwise disjoint and each contains m distinct points. Thus k*m<=p. In particular for f(z)=A(z^m)+z^l B(z^m), every collection of k distinct nonzero interior roots u_i of B with A(u_i)=w satisfies k*m<=p. This constraint does not depend on the degree or analyticity of A or B; it restricts actual common fibers, not coefficients directly. It generalizes the prior single-orbit obstruction.

### Delivery verification
R20 new counts: 152 sixth-radius localization checks, 37877 general pair identities, 17433 small-pair quotient bounds, 350 conditional sextic third bounds, 108 sextic envelope comparisons and 105 exact power-fiber nodes (56025 new counted checks, 775233 cumulative). All 13 simulated build-control checks passed. These tests check algebraic identities and conditional inequalities; they are not proofs of global multivalence. Offline verifier then failed at missing Lake. 44 Lean sources and 185 declarations scheduled for audit. No new kernel-certified claim for R20; the unrestricted conjecture remains open.

## Revision 21 — joint pair block and analytic power descent

R20 host log confirms full PASS, 185 audited declarations, 44 Lean files, 125.28 s Lake wall time, 39 unchanged artifacts.

Track A: retain two exterior roots jointly after removing k other exterior factors by the already audited scaled division. The base uses the exact two-root reversed-Horner bound; restore k factors with the audited coefficientwise restoration. For degree p+k+2 this is an arbitrary-degree recursive majorant. In the sextic case p=2,k=2, the bound for a4 is 20|a1|+6|a2| (previously 28|a1|+6|a2|), and for a5 it is 15|a1|+4|a2| (previously 17|a1|+4|a2|). Thus a4 meets Goodman if |a2|>=|a1|, rather than requiring |a2|>=3|a1|. Critical-origin sextics satisfy every Goodman inequality via the saturated-origin bound and these rows. The full sextic case is still unresolved.

Track B: for analytic g on the disk, if f(z)=g(z^m) is at most p-valent, g is at most q-valent whenever p<(q+1)m. First select a canonical m-th root to bound the valence of g by p. Then use certified finite-order local branches on disjoint neighborhoods to perturb any q+1 distinct preimages of a value to preimages of a nearby value different from g(0). All powered values are now nonzero; the certified power-fiber counting theorem implies (q+1)m<=p, contradiction. In particular g is at most one-valent if p=m. This is degree-independent but not a new unrestricted coefficient bound.

R21 scripts not kernel-verified locally: Lake/Elan are absent. Exact checks do not prove analyticity or valence. No changes to certified R20 mathematical modules or build scheduling.


## R22 — reciprocal differentiation and exact power valence

### Host-confirmed baseline and repairs
R20 is fully certified (185 declarations). R21 passed the arithmetic and build-flow checks. `PowerValenceDescent` elaborated successfully but with an unused tactic; `PairBlockEnvelope` failed at lines 60, 63, 81, 86, 124, with six deprecation warnings as well. R22 corrects these precisely: explicit conditional proof arguments rather than polymorphic `rfl`, typed product degree and evaluation lemmas rather than rewriting the unreduced `id`, a typed continuous pointwise sum, and elimination of the unused change. The R21 final audit did not execute. The new build mode remains intact.

### Track A — sparse exterior quartic via Gauss–Lucas
Let Q be degree four, all its roots have modulus at least one, and q₃=0. Then q₀≠0 and its reciprocal polynomial R=z⁴Q(1/z) has all roots in the closed unit disk. R'=4q₀z³+3q₁z²+2q₂z. The Gauss–Lucas theorem puts all roots of R' in that disk. The polynomial S(z)=z³R'(1/z)=4q₀+3q₁z+2q₂z² therefore has all roots exterior and degree at most two. The certified exterior binomial envelope implies 3|q₁|≤8|q₀| and |q₂|≤2|q₀|. Mathlib API consulted: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/Polynomial/GaussLucas.html . `derivative_roots_closed_disk` is general, while `exterior_quartic_missing_cubic` specializes it. Neither new theorem is yet kernel-verified.

For a bivalent sextic with a₅=0 and saturated opposite pair, P-w=(z²-t)Q with |t|<1, the quotient satisfies q₃=0, a₁=-tq₁, a₃=q₁, a₂=q₀-tq₂. If T=|t|≤1/2, (1-2T)|q₀|≤|a₂|; multiplying the first sparse exterior bound by 1-2T gives 3|a₃|≤6|a₁|+8|a₂|. If T>1/2 then |a₃|≤2|a₁| directly. When a₁=0 the zero fiber is saturated at the origin. Otherwise if |a₃|≤2|a₁| the claim already holds; in the remaining case t=-a₁/a₃ has |t|<1 and yields the opposite pair. Thus the same inequality holds for the entire missing-fifth sextic class. It implies the Goodman third-coefficient inequality but does not by itself establish the fourth one. It is not an unrestricted sextic or arbitrary-degree bound.

### Track B — exact power valence
For any function g, if it is at most q-valent, then g(z^m) is at most qm-valent for m>0: an injective tuple in a fiber partitions by its powered values, with at most q groups and at most m points per group, even for a group containing zero. The upper bound per group is proved from the polynomial X^m-C u and its degree. Combine this with R21 analytic descent and integer division to derive the candidate equivalence `AtMostValent p (fun z => g (z^m)) ↔ AtMostValent (p/m) g` for analytic g. This is a degree-independent reduction, not a general coefficient bound. It is useful when symmetry reduces p to one, or when lower-valence coefficient theorems are available.

### Verification and limits
Local exact verifier: 7,136 reciprocal identities, 892 sparse exterior inequalities, 6,244 missing-fifth pair comparisons, and 2,954 power budget comparisons passed (17,226 additional counted checks; cumulative 820,932). 13 simulated build-flow checks passed. Lean kernel not executed: Lake is missing in this environment. New scripts require host verification, including their ten new axiom-audit entries. No new unrestricted coefficient bound is claimed. No external dependency added. Gauss–Lucas is an existing Mathlib theorem; it is not assumed as a new axiom. The main conjecture remains open.

## R23 — zero-fiber split and diagonal power transfer

Host R22: 820,932 counted exact comparisons and 13 build-flow checks passed; PairBlockEnvelope and PowerValenceDescent compiled without warnings. ReciprocalDerivative failed at 28 (explicit contradiction of 1≤0 needed) and 63 (field_simp already closed the goal), and reported an unused derivative_monomial simp argument. PowerValenceExact failed at 73 (subtype card was simplified too early). R23 explicitly rewrites the cardinality using Fintype.card_coe T and makes all three reciprocal corrections.

### Track A: bivalent zero fibers and sextic fourth coefficient
For P(0)=0, write P=X R. If every root of R is exterior, |a_(j+1)|≤choose(deg R,j)|a_1|. Otherwise choose an interior root u of R, even u=0; P=X(X-u)Q and the certified saturated-pair criterion makes every root of Q exterior. Thus a1=-u q0 and a_(j+2)=q_j-u q_(j+1). If deg P=6 then deg Q=4. Put A=|a1|, B=|a2|, T=|u|. The exterior bound gives |q2|≤6|q0|, |q3|≤4|q0|, |q4|≤|q0|. For T≥1/2, |a4|≤6|q0|+4A≤16A. If no nonzero interior zero has norm less than 1/2, and a1 is nonzero, this case or the exterior simple-zero case applies. If a1=0 the R21 critical-origin theorem handles it. Thus a4 meets Goodman throughout this geometric region, regardless of coefficient ratio.

If a3=a5=0, q1=u q2, q3=u q4, so |q0|≤B+6TA and |a4|≤6|q0|+TA. For T≤5/12 this is at most 6B+37TA≤16A+10B. For T>5/12, |q0|≤(12/5)A and T<1 give |a4|≤(72/5+1)A≤16A. The no-second-root branch has |a4|≤10A. The other Goodman inequalities are immediate for a3=0 or follow from certified R20 tail bounds. The Lean scripts remain pending.

### Track B: conditional power coefficient transfer
For p>0, n>p, the diagonal odd interpolation product has factors (n²-j²)/(p²-j²)≥1 for j<p, yielding D(p,p,n)≥n/p. If b_j=0 unless p divides j, the Goodman right-hand side is exactly D(p,p,n)|b_p|. Thus any sequence satisfying |b_(pk)|≤k|b_p| for k>1 meets Goodman at every index n>p. In conjunction with analytic power-valence descent (g(z^p) at most p-valent implies g at most one-valent), this identifies the remaining reduced linear Bieberbach coefficient hypothesis. The new transfer theorem explicitly assumes the linear bounds; it does not formalize the Bieberbach theorem or derive the sparse series correspondence. This is a conditional, degree-independent reduction.

No new external dependencies. Previously certified modules and build scheduling preserved.

### Delivery verification
R23: 16,875 zero-pair polynomial identities, 2,500 annular-zero fourth bounds, 1,989 sparse sextic comparisons, 800 diagonal weight bounds, and 1,520 power coefficient transfers passed (23,684 new counted exact checks; cumulative 844,616). All 13 simulated build-flow checks passed. The offline verifier stopped at missing Lake, so kernel compilation and the 215-declaration audit are pending.

## Revision 24 — reciprocal polar transformation and missing-fifth sextic closure

R23 host log (2026-12-03) passed: 50 Lean files, 215 audited declarations, 844616 counted exact checks, 13 build-flow checks, 100.71s build. All R23 proof modules preserved unchanged.

For a nonzero exterior polynomial Q of degree d, reflect Q into the closed disk, differentiate, then reflect with fixed degree d-1. Gauss–Lucas gives an exterior polynomial S with S_j=(d-j)Q_j for j<d. The exact-degree weighted coefficient envelope is (d-j)|Q_j| ≤ choose(deg S,j)d|Q_0|. It improves the usual binomial row when degree drops due to missing tail terms; generally degree dependence remains. See Mathlib Algebra.Polynomial.Reverse and Derivative for reflection/evaluation/derivative APIs.

For a closed-disk cubic T with |T_0|≤|leading(T)|/8, Vieta forces at least one root of modulus ≤1/2 and hence |T_1|≤2|leading(T)|. Apply to reciprocal derivative of an exterior quartic Q if |Q_3|≤|Q_0|/2, yielding |Q_2|≤4|Q_0|.

For bivalent sextics a5=0, the certified R23 third row gives 3C≤6A+8B (A=|a1|, B=|a2|, C=|a3|). The zero-fiber split has simple-zero exterior quotient or P=X(X-u)Q. In the latter case T=|u|<1, A=T|q0|, q3=u q4 and |a4|≤|q2|+TA. When T≥1/2 use |q2|≤6|q0|; otherwise |q3|≤|q0|/2 gives |q2|≤4|q0|. For 1/3≤T≤1/2 this gives |a4|≤(12+1)A. For T≤1/3 use q0=a2+u a3+u²q2 and |q0|≤B+TC+4TA. Thus |a4|≤4B+4TC+17TA≤(25/3)A+(68/9)B≤16A+10B. Together with R23 third and R20 tail rows this establishes the complete candidate restricted sextic proof for a5=0, without requiring a3=0.

These new scripts require host Lean verification. Exact checks test polynomial identities and implications with stated premises, not general valence. The full Goodman conjecture remains unresolved.

Delivery checks: 20400 polar checks, 850 disk cubic checks, 2932 quartic checks, 2280 conditional fourth-row comparisons; total new 26462 and cumulative 871078. All 13 build-control checks passed. Local verifier stopped at missing Lake; no R24 kernel certification.

## R25 — small-fifth region and polar gaps

### Host evidence and corrections
R24 passed 871078 exact checks and 13 build-control checks. ExteriorPolar compiled with a letI style warning; SexticMissingFifth failed. Use a typed roots.card equality, rewrite monomial via the inverse of C_mul_X_pow_eq_monomial, and cancel a positive factor using a strict contradiction. Remove the style warning by replacing letI with let. No hypotheses are weakened. All R25 additions require the host kernel/audit.

### Track A: small but nonzero fifth coefficient
Let A=|a1|, B=|a2|, C=|a3|, E=|a5|, and assume E<=B/5. For a saturated opposite pair P-w=(X^2-t)Q, write T=|t|<1 and qj=Q.coeff j. Then |a1|=T|q1|, a2=q0-t q2, a3=q1-t q3, a5=q3, deg Q=4 and all Q roots are exterior. If T>1/4, |q1|<=4A and C<=4A+E. If T<=1/4, B<=(1+6T)|q0|<=2.5|q0|, so E<=|q0|/2. The reciprocal derivative has three closed-disk roots, at least one of modulus <=1/2 by the product of roots. Its first and second elementary symmetric sums have moduli <=5/2 and <=2 respectively. Reversing the coefficient relations gives 3|q1|<=10|q0| and |q2|<=4|q0|. Thus (1-4T)|q0|<=B, and multiplication by the nonnegative 1-4T yields 3|q1|<=12A+10B. Consequently C<=4A+(10/3)B+E<=4A+(53/15)B. If a1=0 use the double-zero factor t=0. Otherwise the certified quadratic localization produces a pair whenever C>3A+E/3, and in the complementary case the desired bound follows immediately. This proves the third Goodman row in the small-fifth region if the Lean scripts compile. The fourth row for arbitrary nonzero a5 is NOT established by this proof. The R24 missing-fifth complete proof is repaired but still not verified.

### Track B: arbitrary-degree polar gap
For exterior Q of degree d>0, let m<d be its largest nonleading nonzero coefficient index. The polar transform has degree <=d-1 by reflection and differentiation. All coefficients at indices j<d equal (d-j)qj. The gap therefore forces exact transformed degree m, giving (d-j)|qj|<=d*choose(m,j)|q0|. Apply to P=X^p Q when a p-fold zero saturates the allowed valence, transferring the same inequality to a_{p+j} relative to a_p. No restriction on d or p; the actual bound is still degree-dependent and requires the top coefficient gap and saturation. This is not an unrestricted Goodman inequality.

### Checks
R25 added 850 cubic comparisons, 5864 exterior quartic row comparisons, 27788 small-fifth pair comparisons and 4608 polar gap comparisons (39110 total). All passed, with 910188 cumulative exact checks. Constructed factor products test algebraic implications, not bivalence itself. 13 simulated build-control checks passed. Actual Lean verification stopped at missing Lake. Manifest and incremental ZIP reconstruction checked separately.

## Revision 26 — apply over certified R25
R25 host: 54 sources, 234 audited declarations, 910,188 counted arithmetic comparisons, 13 simulated build checks, 121.16s incremental Lake build, no errors/warnings. R26 preserves all prior mathematical sources.

Track A: `SexticSmallFifthComplete.lean`. For a disk-root cubic with constant norm at most 8/27 of the leading norm, one root has norm at most 2/3. Its linear and quadratic coefficient norms are bounded by 7/3 and 8/3 times the leading norm. Gauss–Lucas on the reciprocal derivative gives the exterior quartic implication |q3|≤(32/27)|q0| ⇒ |q2|≤(14/3)|q0| and 3|q1|≤(32/3)|q0|. For bivalent sextics with E=|a5|≤B/5 and A=|a1|, B=|a2|, C=|a3|, the certified R25 bound C≤4A+53B/15 is available. In the saturated zero fiber P=X(X-u)Q, T=|u|, A=T|q0|, q3=a5+u q4. For T≤1/2, B≤3|q0| and |q3|≤E+A≤(11/10)|q0|, so the improved quartic inequality holds. For T≤5/16, |q0|≤B+TC+(14/3)TA; |a4|≤(14/3)|q0|+TE+TA. Substitution gives weights at most 16 and 10. For 5/16<T≤1/2, |q0|≤16A/5 and the same tail inequality implies the target. For T≥1/2 the ordinary binomial bound yields |a4|≤16A. The simple-zero case follows from the exterior quintic quotient. Combined with the R25 third row and R20 tail rows, every Goodman inequality follows under E≤B/5. General sextics remain unresolved.

Track B: `PowerWeightScaling.lean`. Factor D(p,k,n) as 2k(n-p)/(n²-k²) times choose(n+p,p+k) times choose(n-k,p-k). Vandermonde's identity implies choose(N,K)≤choose(mN,mK) for positive integers m: the summand splitting off one block of N elements is choose((m-1)N,(m-1)K)*choose(N,K), and its first factor is at least one. The rational prefactor is scale invariant, so D(p,k,n)≤D(mp,mk,mn) for all valid indices. A reduced coefficient row transfers to a lifted coefficient sequence at multiple indices by embedding the reduced sum in the larger nonnegative sum. This is conditional on the reduced Goodman row, not a proof of unrestricted coefficient inequalities or the Bieberbach theorem. Combined with the certified analytic valence descent, it supplies a general-degree and general-valence route for pure-power precompositions with exact multiples of the reduced valence.

Eight new audit declarations; 56 Lean sources. Local arithmetic and simulated build checks are not Lean kernel verification. Run `python -X utf8 verify_build.py`; retain `.lake` and all shared packages. Full conjecture remains open.

R26 final local verification: 19,634 new exact comparisons, 929,822 cumulative, all 13 build-control tests passed; full offline verifier stopped at missing Lake. All eight new declarations await host kernel verification.

## R27 — medium fifth coefficient and power lifts
R26 host passed 929,822 counted exact checks and built SexticSmallFifthComplete without warnings; PowerWeightScaling failed on the antidiagonal namespace and two redundant ring tactics. R27 avoids naming the antidiagonal directly, selects the summand explicitly, and removes the redundant tactics.

Let A=|a1|, B=|a2|, E=|a5|. Under E≤A+B/7 and an opposite pair with T=|t|≤1/3, use the exact identity A=T|q1|. If T≤3/14, the ordinary quartic bounds yield E≤(4T+(1+6T)/7)|q0|≤58/49 |q0|<32/27 |q0|. The medium-cubic estimate from the R26 compiled module yields |q2|≤14/3 |q0| and 3|q1|≤32/3 |q0|. Multiplying the latter by 1−14T/3≥0 and using (1−14T/3)|q0|≤B gives |q1|≤14A/3+32B/9. If T≥3/14 the first identity directly gives |q1|≤14A/3. In either case |a3|≤|q1|+E/3≤5A+4B. If there is no root of the odd quadratic inside radius 1/3, the certified localization implication gives |a3|≤3A+E/3. This proves the third Goodman row in the stated region, subject to compilation; combining with the certified fourth row for A≤B gives all rows in that intersection. The new region is not a superset of the old small-fifth region for every A/B; use the union of both.

PowerSparseLift uses the simultaneous scaling row theorem at multiple indices and nonnegative weights at all other indices, with zero lifted coefficients there. Analytic valence descent supplies reduced valence p for a power lift of valence mp. The reduced coefficient theorem and coefficient correspondence remain explicit premises. No unrestricted sharp coefficient inequality is claimed.

Local R27 verification: 58 Lean sources, 248 scheduled audit declarations, 31,399 medium-fifth comparisons, 33,722 polar implications, 756 power rows (65,877 added, 995,699 cumulative counted exact checks), and 13 build-flow tests passed. Full offline verification terminated at missing Lake; no new kernel certification.

## R28 — medium-fifth completion and general near-degree rows
R27 host: 58 sources, 248 audited declarations, 995,699 counted exact comparisons, 13 build-flow checks, 34.89 s incremental build, no errors or warnings. All previous mathematical modules preserved.

Track A: SexticMediumFifthComplete. For cubic roots in the closed disk, constant norm <= 27/64 times leading norm forces a root of modulus <=3/4. The first two nonleading coefficient bounds become 5/2 and 11/4 times the leading norm. Reciprocal differentiation transfers these to exterior quartics: |q3|<=27|q0|/16 implies |q2|<=5|q0| and 3|q1|<=11|q0|. To prove all sextic rows under E=|a5|<=A+B/7, use certified third bound C<=5A+4B and the existing fourth row when A<=B. Otherwise B<=A. For P=X(X-u)Q, T=|u|, A=T|q0|, B<=|q0|+4A and |q3|<=E+A, so |q3|<=(1+18T)|q0|/7. For T<=3/8 apply the certified 14/3 polar second-row estimate. For T<=31/100, |q0|<=B+TC+(14/3)TA and |a4|<=(14/3)|q0|+2TA+TB/7. Substitution gives an A weight below 15 and a B weight below 10.5; the excess over 10 is absorbed by B<=A. For 31/100<=T<=3/8, |q0|<=100A/31 and the same tail bound suffices. For 3/8<=T<=1/2, use the new 5|q0| estimate and |q0|<=8A/3. For T>=1/2 the ordinary binomial estimate gives |a4|<=16A. Simple zero fiber is handled by the existing exterior quintic bound. No balance assumption remains. This does not settle sextics outside the medium and small fifth regions.

Track B: NearDegreeGoodman. Absolute odd interpolation weights increase in n, since the numerator factors are positive and increasing on n>p, and the absolute denominator is fixed. At n=p+1, the exact formula is D(p,k,p+1)=2k choose(2p+1,p-k+1)/(p+k+1). For k=p the weight is 2p. For k<p, the binomial index lies between 2 and p, so the binomial is at least choose(2p+1,2)=p(2p+1). Hence D>=2p>=p+2-k. This dominates both triangular weights from the certified two-exterior-root Horner estimate for degree p+2 and zero constant coefficient. Expanding the recursive majorants gives weights p+2-k and p+1-k for the two final coefficients. All higher coefficients vanish. The resulting candidate theorem addresses every positive valence p, without fixing p numerically, but still restricts the degree to p+2. The general analytic coefficient problem remains open.

All new declarations pending host kernel verification. Exact arithmetic tests verify the coefficient identities and implications under explicit premises, not bivalence itself.

R28 local verification: 26,484 new counted exact comparisons, 1,022,183 cumulative, 13 build-control checks passed. Offline verifier stopped at missing Lake. 60 Lean sources, 257 scheduled audit declarations.

## R29 — quadratic triangular rows and Newton cancellation
R28 host passed 1,022,183 counted exact comparisons and 13 build-flow checks. SexticMediumFifthComplete compiled without warnings. NearDegreeGoodman failed at line 113 because the uninstantiated sum_range_succ rewrite split the existing range p+1 on the left, not range p+2 on the right. Explicitly select f=u, n=p+1.

Track A: ThreeNearDegree. For r=p+1-k the three-root weights are (r+1)(r+2)/2, r(r+2), r(r+1)/2. For p>=3 the first Goodman weight dominates the triangular first weight: if k=p use 2p>=3, if k=p-1 use choose(2p+1,2), otherwise use choose(2p+1,3) and 2p(2p-1)/3 >= (p+1)(p+2)/2. From the factorial formula, D(p,k,p+2)/D(p,k,p+1)=(2p+2)((p+1)^2-k^2)/((p+2)^2-k^2)>=2 for p>=2. Thus the second Goodman row dominates twice the first triangular bound, hence r(r+2). The third row dominates the first triangular bound by monotonicity. Expanding the second Horner moment into a quadratic triangular sum and using these weight comparisons covers all coefficients at degree p+3 for p>=3. The p=2 degree-five case was already certified in R19. No claim for p=1 or arbitrary degree.

Track B: ExteriorNewton. If all roots of Q are exterior, the reciprocal-root Newton identity gives |2q0 q2-q1^2|<=d|q0|^2. Proof without division: multiplying by X-a changes the expression to a^2 times the old expression minus the old constant coefficient squared; use |a|>=1 and induction over the multiset of roots, then multiply by the leading scalar. Combining |q1|<=d|q0| and the triangle inequality yields 2|q2|<=d(|q0|+|q1|). For P=X R with R exterior and degree 5, this yields |a3|<=5/2(|a1|+|a2|), stronger than the Goodman third row. The fourth row follows from |a4|<=10|a1|; all later rows follow from the certified sextic tail theorem. The saturated two-zero case still requires work outside previously certified coefficient regions. This Newton method applies to exterior polynomials of arbitrary degree.

New declarations remain pending Lean verification; arithmetic tests check identities and inequalities, not full multivalence.

R29 local regression: 97,417 added counted comparisons, 1,119,600 cumulative; 13 build-flow tests passed. Offline verification stopped at missing Lake. 62 Lean sources, 265 scheduled audit declarations.

## R30 — saturated zero-pair Newton cancellation and unified near-degree theorem
R29 host: 62 sources, 1,119,600 counted arithmetic checks, 13 simulated build-flow checks passed; 113.29 s build. NearDegreeGoodman and ThreeNearDegree compiled cleanly. ExteriorNewton failed at the empty multiset, because the polynomial coefficient of 1 reduced to an AddMonoidAlgebra expression. The explicit coefficient rewrites in R30 avoid that unfolding. R29 audit did not run.

Track A: ZeroPairNewton. For P=X(X-u)Q, with Q exterior and d=natDegree Q, set a_j=P.coeff j and q_j=Q.coeff j. Exact cancellation: 2q0 a3=q1(q0+a2)-u(2q0 q2-q1^2). The second Newton inequality and |q1|<=d|q0| bound the right side by d|q0|(|q0|+|a2|+|u||q0|); use |a1|=|u||q0|. If Q is nonzero, its constant term is nonzero since 0 cannot be an exterior root. This proves 2|a3|<=d(|q0|+|a1|+|a2|) at arbitrary degree. For degree-six P and |u|>=2/3, d=4 and |q0|<=3|a1|/2 imply |a3|<=5|a1|+2|a2|. The certified annular fourth inequality applies as well. Combine with the simple-zero case and critical-origin theorem: all Goodman inequalities for any bivalent sextic whose nonzero interior zeros have modulus at least 2/3. This does not cover all saturated zero pairs.

Track B: NearDegreeComplete. For a polynomial of arbitrary degree d>p with all coefficients at indices p<j<d zero, the already certified sparse leading theorem gives |a_d|<=sum_{k=1}^p |a_k|. Target monotonicity and the linear first-row bound give D(p,k,d)>=1. This is the sharp Goodman row (not a sharp constant for the sparse class). In particular it covers d=p+1. Combine this with the p+2 and p+3 near-degree results and the separately certified bivalent quintic theorem to obtain every Goodman row for p>=2 and degree<=p+3, including degrees<=p where the coefficients vanish. A strict polynomial counterexample at p>=2 must have degree>=p+4. No degree bound independent of p has been proved for the general analytic conjecture.

R30 arithmetic additions: 54,670 zero-pair identities and inequalities, 5,000 outer-zero sextic comparisons, 6,930 sparse-leading weight comparisons (66,600 total; 1,186,200 cumulative counted checks). Samples use exact rational reciprocal factors and both signs of the second zero, including degree drops; these are tests of the algebraic implications, not tests certifying valence. Seven new declarations, 64 Lean sources, 272 scheduled audit entries. Local kernel verification pending.

R30 full offline verifier: all arithmetic tests passed in 30.09s; all 13 build-flow checks passed in 0.94s; stopped at missing Lake. No new kernel certification.

## Revision 31: higher Newton cancellation, saturated-origin degree threshold, and genuine power lifts

R30 host certificate: 64 Lean sources, 272 audited declarations, 1,186,200 counted exact comparisons, 13 build-control regressions, 74.37 seconds Lake wall time, no warnings or errors. The global conjecture remains open. R31 changes no preexisting mathematical Lean source. All new proof scripts are pending host Lean verification.

### Third Newton power sum and degree-eight simple-zero class
For an exterior polynomial Q, let U=|q0|, L=|q1|, d=deg Q and N2=2q0 q2-q1^2, N3=q1^3-3q0 q1 q2+3q0^2 q3. The R30 bound is |N2|<=d U^2. The new identity for R=(X-a)Q is N3(R)=(-a)^3 N3(Q)+q0^3. Induction over the exterior root multiset followed by multiplication by the leading scalar gives |N3|<=d U^3. It includes repeated roots and avoids dividing by q0 until a strictly positive norm is justified. The exact identity 6q0^2 q3=2N3+q1^3+3q1 N2 yields 6|q3|<=2d U+(3d+4)L when L<=2U. For P=X Q with d<=7, the R30 two-coefficient Newton estimate handles the third coefficient. The new third Newton estimate handles the fourth when L<=2U, and the binomial bound 35U handles it when L>=2U because 16U+10L>=36U. For every n>=5 the binomial coefficient of the exterior quotient is <=35; the Goodman weight D(2,1,n)>=35. Thus all rows hold for this restricted degree-at-most-eight class, even without imposing bivalence separately. This condition is not a claim that every such polynomial is bivalent.

### General saturated-origin theorem
If P is at most p-valent, p>0, and its coefficients below p vanish, R18 gives |a_n|<=choose(deg P-p,n-p)|a_p|. The diagonal Goodman weight equals choose(n+p-1,n-p); comparison of the upper binomial arguments proves the target whenever deg P<=n+2p-1. In particular all rows follow for deg P<=3p. This does not improve the unrestricted near-degree result, since saturation is an additional hypothesis.

### Enlarged sextic zero-pair region
Let A=|a1|, B=|a2| and T=|u| for a saturated zero pair P=X(X-u)Q. R30 yields |a3|<=2(U+A+B), A=T U. For u nonzero, 2A<=T(3A+2B) implies 2U<=3A+2B and therefore |a3|<=5A+4B. For the fourth row use the certified outer-annulus result when T>=1/2 and the balanced result when A<=B. A particularly simple corollary is T>=2/5 when A<=B. The complete theorem includes simple/critical origin cases, using the universal condition on nonzero interior zeros. The remaining unrestricted sextic case is not solved.

### Actual power-sparse polynomials
The certified R27 transfer took two independent coefficient sequences and a coefficient correspondence premise. R31 uses Mathlib Polynomial.expand and Polynomial.contract, with their coefficient/evaluation identities, to derive the correspondence rather than assume it. For positive m and p>=2, a polynomial at most mp-valent with coefficients supported on multiples of m and degree at most m(p+3) contracts to a p-valent polynomial of degree <=p+3. Its certified near-degree result lifts to all indices. The lifted theorem requires the symmetry and scaled degree cap, not the general conjecture as an assumption.

### Verification
The exact tests check cubic Newton identities and modulus inequalities on Gaussian-rational normalized reciprocal factors, degree-eight exterior quotient rows on real rational factors, saturated diagonal weight comparisons, the conditional relative-zero bounds, and power expansion/contraction row comparisons. Arbitrary generated zero-pair products need not be bivalent; the balanced fourth bound is deliberately not tested on products lacking that premise. New arithmetic checks: 2,892 + 13,122 + 1,440 + 14,085 + 400 = 31,939. Cumulative: 1,218,139. Full offline verifier passed the manifest, arithmetic and 13 build-control checks (arithmetic 32.42 s), then stopped at missing Lake. 68 Lean source files and 284 audit targets. The first local command was blocked by the streaming interface; an initial foreground run timed out before test output. The successful rerun used reduced redundant sampling; only its completed tests are counted. No proof shortcuts or warning suppression.

## Revision 32: fourth-order reciprocal Newton sums and arbitrary-degree polar gaps

R31 host: arithmetic suite 1,218,139 counted checks, 13 simulated build checks, all 68 sources compiled, 284 declarations printed standard axiom dependencies; strict status FAILED because of one deprecation warning. R32 replaces the deprecated extensionality API, without disabling warnings.

For an exterior Q with coefficients q_j, N4=4q0^3 q4-4q0^2 q1 q3-2q0^2 q2^2+4q0 q1^2 q2-q1^4. Multiplication by X-a sends N4 to a^4 N4-q0^4; hence |N4| <= deg(Q)|q0|^4. The exact identity 24q0^3 q4=q1^4+6q1^2 N2+3N2^2+8q1 N3+6N4 gives |q4|<=24|q0| when deg Q<=8 and |q1|<=2|q0|. For P=XQ, deg Q<=8, the third row follows from the second Newton sum. For the fourth row, split at |q1|=4|q0| and use the third Newton sum or the binomial estimate 56|q0|. For the fifth row split at |q1|=2|q0|, using the fourth Newton sum or 70|q0|. The sixth row follows from the binomial 56 and all higher rows from the maximal binomial 70 and target monotonicity. This restricted degree-nine result does not imply the unrestricted bivalent degree-six case.

For the polar transformation S=dQ-zQ', m=deg S<d, the weighted exterior bound is (d-j)|q_j|<=d choose(m,j)|q0| for j<d. Using choose(m,j)(m+1)=choose(m+1,j)(m+1-j) and d>=m+1 gives d choose(m,j)<=(d-j)choose(m+1,j) for j<=m. If j>m the weighted estimate gives q_j=0. Thus every nonleading coefficient obeys |q_j|<=choose(m+1,j)|q0|. If P=X^p Q is p-valent and m<2p, this weight is dominated by the diagonal Goodman weight choose(n+p-1,n-p) for n=p+j>p. The leading coefficient is bounded by |q0| and all higher coefficients vanish. The degree of Q may be arbitrarily large: a gap before the leading term is sufficient. No new unrestricted coefficient inequality claimed.

Local verifier: 5,098 new Newton checks, 7,294 degree-nine comparisons, 45,920 polar-gap comparisons; all 58,312 new checks passed. All 13 build-control checks passed. Missing Lake prevented kernel verification. New Lean modules and warning fix require host build; regression arithmetic verifies the stated algebraic estimates, not arbitrary multivalence.

## Revision 33: zero-pair third Newton cancellation and simple-zero polar gaps

R32 host: all 1,276,451 counted arithmetic comparisons and 13 build-flow checks passed. SaturatedPolarGap compiled cleanly. PowerNearDegree failed because its coefficient object is Finsupp, not an ordinary function; R33 uses Finsupp.ext after AddMonoidAlgebra.ext. ExteriorFourthNewton had an unconstrained intermediate in a real transitivity proof at n=6; R33 explicitly uses D(2,1,6)=64 and 56<=64. No warnings suppressed.

### Zero-pair fourth coefficient
Write P=X(X-u)Q, U=|q0|, A=|a1|=|u|U, B=|a2|, d=deg Q. With N2=2q0q2-q1^2 and N3=q1^3-3q0q1q2+3q0^2q3, direct expansion gives 6q0^2 a4=(2q0+a2)q1^2+3a2 N2-2u N3. The exterior estimates |q1|<=dU, |N2|<=dU^2 and |N3|<=dU^3 give 6|a4|<=d^2(2U+B)+3dB+2dA. For d=4, the earlier relative-zero third-row sufficient condition 2A<=|u|(3A+2B) and u nonzero implies 2U<=3A+2B. Substitution gives 6|a4|<=56A+60B, hence |a4|<=16A+10B. Thus the full sextic sequence follows under the relative-zero condition alone, without the previous disjunction of balance or a half-radius bound. Simple zero and critical-origin cases are covered by previous results. This does not establish the unrestricted sextic theorem.

### Simple-zero polar gap
For P=XQ, exterior Q, S=exteriorPolar Q, m=deg S<=6, there is no cap on d=deg Q. For d<=7 use the previous degree-eight result. Otherwise |s_j|=(d-j)|q_j| for j<d, and S is exterior. Its second Newton bound gives 2(d-2)|q2|<=m(dU+(d-1)B), where B=|q1|. For d>=8, m<=6 this is <=2(d-2)(5U+4B). For B<=2U, the third Newton bound on S gives 6(d-3)|q3|<=2mdU+(3m+4)(d-1)B, dominated by 6(d-3)(16U+10B). If B>2U, the nonleading polar bound |q3|<=35U suffices. Every coefficient is <=35U by the effective binomial bound choose(m+1,j), the leading exterior bound and vanishing tail. For n>=5 use D(2,1,n)>=35. Thus all valence-two Goodman rows hold for P=XQ with exterior Q of polar degree <=6, even at arbitrarily large total degrees. Exterior-root and gap conditions remain essential.

### Verification
Local arithmetic: 9,472 zero-pair fourth Newton identities and root comparisons, 22 relative-zero fourth comparisons, 25,550 small-polar degree-independent comparisons. Total new 35,044; cumulative 1,311,495. Full arithmetic suite took 28.99 s; 13 build-control checks passed. Full offline verifier stopped at missing Lake. All six new declarations and the two repairs require host kernel verification. The new tests check exact identities and inequalities, not arbitrary multivalence. The initial streaming execution request was rejected before execution; only completed foreground tests are counted.

## Revision 34: two adjacent sparse tail terms and seven-polar simple-zero class

R33 host ran the arithmetic suite and build-flow checks successfully; PowerNearDegree, ExteriorFourthNewton, and ZeroPairFourthNewton compiled cleanly. SimpleZeroPolar failed at `exact_mod_cast hd8` because the target was a local real abbreviation `d`; unfold that abbreviation before exact_mod_cast. Also explicitly unfold S for the analogous polar-degree cast. No change to theorem assumptions.

### Two sparse adjacent tail terms
For every 1<=k<=p<n, the first row satisfies D(p,k,p+1)>=p+1. For k=p this follows from D=2p; otherwise choose(2p+1,p-k+1)>=choose(2p+1,2)=p(2p+1) gives D>=2kp>=p+1. The absolute odd Lagrange product divided by its target index is nondecreasing for target indices above p, since each numerator n^2-j^2 is nonnegative and nondecreasing. Hence D(p,k,n)>=n. For normalized P of degree N>=p+2, suppose all coefficients p<j<N-1 vanish. At-most-p valence implies at-most-(N-2) valence. The certified two-exterior-root theorem at valence N-2 gives |a_(N-1)|<=sum_(k=1)^p (N-k)|a_k| and |a_N|<=sum_(k=1)^p (N-1-k)|a_k| after eliminating the zero intermediate coefficients. The new D>=n inequality dominates both rows, and all remaining high coefficients vanish. This is a complete candidate theorem over arbitrary degree and valence for the stated sparse class. It is not a proof for general non-sparse polynomials.

### Fourth Newton linear estimate and seven-polar extension
For exterior Q with degree<=8, U=|q0| and B=|q1|<=2U, use the audited homogeneous Newton identities and estimates (R33 modules compiled) to obtain |q4|<=10U+7B: in the fourth identity, bound B^4<=8U^3 B, B^2|N2|<=16U^3 B, |N2|^2<=64U^4, B|N3|<=8U^3 B and |N4|<=8U^4. Thus 24U^3|q4|<=240U^4+168U^3B. Handle U=0 by the binomial bound. For P=XQ and S=exteriorPolar Q with m=deg S<=7 and d=deg Q>=9, |s_j|=(d-j)|q_j| for j<d. The second Newton inequality proves the third Goodman row since 7d<=10(d-2) and 7(d-1)<=8(d-2). For the fourth row, when B<=4U use the scaled third Newton estimate on S: 6(d-3)|q3|<=14dU+37(d-1)B, dominated by 6(d-3)(16U+10B); otherwise the effective polar binomial envelope gives |q3|<=56U. For the fifth row, when B<=2U, the new linear fourth estimate on S gives (d-4)|q4|<=10dU+7(d-1)B, dominated by (d-4)(35U+20B); otherwise |q4|<=70U suffices. For n=6, choose(8,5)=56<=D(2,1,6)=64; for n>=7 the effective binomial maximum 70 is <=D(2,1,7)=105. Leading and vanishing coefficients are treated separately. For d<=8 use R32's degree-nine result. Thus every valence-two Goodman row is obtained for this exterior quotient class with no total degree cap, widening the polar-degree cap from six to seven. Exterior-root and sparsity constraints remain necessary to this argument.

### Verification
New exact checks: 2,625 target-index weights, 4,410 sparse two-tail comparisons, 794 fourth Newton linear comparisons, and 26,784 seven-polar comparisons. Total new 34,613; cumulative 1,346,108. Full local arithmetic suite passed in 30.78 s; all 13 build-control checks passed. Full offline verifier stopped at missing Lake. Initial streaming command was rejected without execution; subsequent foreground run completed. Five new declarations and the corrected module require host kernel verification. The counted tests check algebra and majorants, not arbitrary multivalence. No unrestricted solution or literature novelty claim.

## Revision 35: retained quotient ratios and expansion lifts
R34 host: 74 sources, 1,346,108 exact checks and 13 build-flow checks passed. SimpleZeroPolar and SimpleZeroSevenPolar compiled; TwoSparseTail parser error prevented audit. R35 fixes the adjacent `|*|` token and replaces a broad cast normalization with a targeted rewrite.

For P=X(X-u)Q with exterior Q, write U=|q0|, L=|q1|, A=|a1|, B=|a2|, d=deg Q. If L<=cU with c>=0, then A=|u|U, U<=B+cA. The second and third Newton identities (R30/R33) now give 2|a3|<=(c^2+d)A+2cB and 6|a4|<=(2c^3+2d)A+(3c^2+3d)B, after cancelling U and U^2 respectively; zero Q handled separately. With d=4 and c=12/5, these imply both Goodman rows; combine with the certified sextic tail. No radius or fifth coefficient restriction. These are structural restrictions, not an unrestricted sextic solution.

PowerSexticRegions generalizes actual expansion row transfer and applies it to sparse polynomials of degree 6m, valence 2m, with |a_(5m)|<=|a_m|+|a_(2m)|/7. Also applies to expansions of X times an exterior quotient with polar degree <=7, regardless of total degree. Uses already compiled lower-valence theorems, not the general conjecture.

Verification: 4,610 exact quotient-ratio comparisons, 560 restricted sextic comparisons, 288 lifted weight comparisons, 5,458 new total. Independent new test run exited successfully. Full local verifier attempt interrupted; rerun printed all PASS lines including the new block (1,351,566 counted comparisons), but no exit code was recorded. Separate 13 build-flow tests passed. Lake not available. Five new declarations and parser repair require host kernel verification. No proof shortcuts or warning suppression. No claim of novelty or solution.

## Revision 36 — December 3, 2026
**Baseline:** R35 strict host PASS; 309 declarations audited with standard Lean axioms only, 76 sources, 91.98 s incremental build, 71 unchanged artifacts.

### Track A: arbitrary-degree three sparse tails
For valid k,p,n, the exact recurrence is
D(p,k,n+1)(n-p)((n+1)^2-k^2)=D(p,k,n)(n+p+1)(n^2-k^2).
For p>=3, n>=p+2, set s=n-p, x=n-k, y=n+k, v=n+p+1. Then s>=2, x,y>=s, v>=s+7. The inequalities s(x+1)(x+2)<= (s+4)x^2 and s(y+1)<=(s+1)y, together with (s+4)(s+1)<=(s+7)s, establish s(x+1)(x+2)(y+1)<=v x^2 y. Thus D grows at least as fast as (n-k)(n+1-k) over this range. The R29 first-row and second-row comparisons supply the base case n=p+2. For p=2 the explicit formulas D(2,1,n)=n(n^2-4)/3 and D(2,2,n)=n(n^2-1)/6 give the same comparison.

Let q=N-3>p and r=q+1-k. The three exterior-root coefficient weights (r+1)(r+2)/2, r(r+2), r(r+1)/2 are dominated by the new quadratic weights at q+1,q+2,q+3. Apply the established three-root theorem with enlarged valence q and omit zero coefficients between p and N-2. Degree N=p+3 is the certified near-degree case. This proves candidate complete Goodman rows for P=sum_{k=1}^p a_k z^k + a_{N-2}z^{N-2}+a_{N-1}z^{N-1}+a_N z^N under at-most-p-valence, p>=2, N>=p+3. In particular degree six, p=2, a3=0 is covered, without restricting a5. This is still sparse; unrestricted degree p+4 is not established.

### Track B: adaptive sextic quotient
For P=z(z-u)Q and exterior Q of degree four, write A=|a1|, B=|a2|, U=|q0|, L=|q1|. R35 gives 2|a3|<=(c^2+4)A+2cB and 6|a4|<=(2c^3+8)A+(3c^2+12)B when L<=cU and c>=0. Under (c^2-6)A<=(8-2c)B, the third row follows. If B>=A, the certified paired-block fourth row gives the fourth. Otherwise the adaptive condition implies c<=3 (since c>3 would imply 3A<=2B<A*2), and the fourth follows from the c=3 ratio bound. The existing tail theorem supplies all n>=5. In particular c=3 is allowed for 3A<=2B. No arbitrary radius constraint.

### Track C: degree eight zero-pair exterior class
For P=z(z-u)Q, deg Q<=6, all quotient roots exterior, L<=2U, the coefficient identities give U<=B+2A, A=|u|U. R35 ratio estimates yield |a3|<=5A+2B and 6|a4|<=28A+30B. Third Newton gives 6|q3|<=56U, and exterior binomial bounds |q4|<=15U, hence |a5|<= (101/3)A+(28/3)B. All remaining coefficients satisfy |a_n|<=20(U+A)<=60A+20B, dominated by D(2,1,n),D(2,2,n) for n>=6. These coefficient inequalities require no separate at-most-two-valence hypothesis; that does not imply valence automatically.

### Validation
78 Lean sources, 319 audit declarations scheduled. 2,790 recurrence identities; 2,700 quadratic comparisons; 5,400 three-tail comparisons; 8,800 adaptive comparisons; 38,160 degree-eight zero-pair exact real-rational samples. Total 57,850 new checks, 1,409,416 cumulative counted comparisons. Full arithmetic process returned 0 in 33.82 s. Foreground verifier timed out before completing build-control step; independently all 13 simulated checks passed. Lake missing locally; all ten new declarations are candidates pending host kernel audit. No warning suppression or forbidden proof shortcuts. Tests verify inequalities on exact rational inputs, not general multivalence. No unrestricted sharp coefficient inequality newly certified.

## R37 — four exterior factors and degree-nine zero pairs
R36 host: 1,409,416 arithmetic comparisons and 13 build-flow checks passed, ZeroPairExtended built; ThreeSparseTail failed at line 31 with a redundant `ring` after `field_simp`. R37 removes the extra tactic, preserving hypotheses.

### Track A: degree p+4 for arbitrary p>=4
For b_j=|a_j|, set r=p+1-j, M=sum b_j, W=sum r*b_j, V=sum r(r-1)b_j/2, K=sum r(r+1)(r+2)b_j/6. The existing four-factor paired-block recursion yields the exact four majorant rows K+V+4W-M, 3K+2V+3W, 3K+V+W, K. The cubic moment is the Horner moment of the twice-prefixed input. These weights are dominated by D(p,j,p+i) for all p>=4 and 1<=j<=p, i=1..4. The first-row comparison uses the binomial formula and monotonicity through the middle of the binomial row; for r>=4 it uses choose(2p+1,4), yielding the lower bound (2p+1)(2p)(2p-1)/12. For r<=3 use choose(9,r). The second row is at least three times the first; target-index monotonicity handles subsequent rows. Thus all coefficients are covered for degree p+4 at p>=4, and the previous near-degree theorem handles smaller degrees. A strict polynomial counterexample at p>=4 would have degree at least p+5. All new Lean declarations await host kernel verification.

### Track B: degree-nine zero-pair exterior class
For P=z(z-u)Q, all roots of Q exterior, deg Q<=7, |q1|<=3|q0|/2, write A=|a1|, B=|a2|, U=|q0|. Then U<=B+3A/2. The prior ratio Newton bounds cover the third and fourth coefficients. The third and fourth Newton inequalities give |q3|<=103U/12 and |q4|<=41U/2. Exterior binomial estimates give |q5|<=21U and every |qj|<=35U. The transferred row |a_(j+2)| <= (3L/2+M)A+LB when |qj|<=LU, |q_(j+1)|<=MU proves the fifth and sixth rows and all remaining rows via target-index monotonicity. No independent bivalence assumption is required for these coefficient inequalities, and they do not imply bivalence.

### Validation
80 Lean sources and 331 scheduled audit declarations. New exact checks: 3,465 four-block identities, 16,170 weight comparisons, 22,680 four-exterior-root comparisons, 28,000 degree-nine zero-pair comparisons, total 70,315. All 1,479,731 cumulative counted comparisons passed in three separately completed batches; all 13 simulated build-control checks passed separately. The combined verifier timed out; Lake missing locally. No new kernel certification, no warning suppression or forbidden proof shortcuts.

## R38 — trivalent tail, degree-ten zero pairs and counterexample localization
R37 host: ThreeSparseTail and ZeroPairNine compiled without warnings; FourNearDegree alone failed. Repair the four no-progress dsimp calls, and migrate all thirteen if_pos/if_neg references in this module to ite_eq_left/ite_eq_right, already used in PairBlockEnvelope. Preserve all hypotheses and strict verification.

### Track A: trivalent degree seven
The paired-block envelope gives coefficient rows (24,12,4), (45,20,6), (36,15,4), (10,4,1) at n=4,5,6,7 respectively. Goodman weights are (14,14,6), (70,64,21), (216,189,56), (525,448,126). All rows except n=4 follow without any further restriction. The n=4 row follows if 5|a1|<=|a2|+|a3|. Thus a trivalent counterexample of degree at most seven must have degree exactly seven, violate n=4 and have |a2|+|a3|<5|a1|. Combining with R37 gives all tail rows n>=p+2 at degree <=p+4 and arbitrary p>=3. The unrestricted degree-p+4 theorem for p>=4 remains pending the repaired kernel build.

### Track B: degree ten two-zero exterior class
For P=z(z-u)Q, deg Q<=8, all roots of Q exterior, |q1|<=|q0|/2, apply the previous ratio Newton bounds with c=1/2. Write A=|a1|, B=|a2|, U=|q0|. Then |a3|<=33A/8+B/2, |a4|<=65A/24+33B/8, |q3|<=5U, |q4|<=27U/2. The transfer row yields |a5|<=16A+5B, |a6|<=251A/4+27B/2, |a7|<=56A+56B. For n>=8, binomial bounds <=70U and U<=B+A/2 yield |a_n|<=105A+70B; monotone Goodman weights dominate this. All n>2 follow, with no independent bivalence assumption. This structural class does not imply bivalence.

### Track C: combined sextic counterexample localization
A strict violation at n>2 of a normalized bivalent polynomial P of degree six must satisfy n=3 or 4, a1 and a3 nonzero, |a5|>|a1|+|a2|/7 and, if n=4, |a2|<|a1|. Moreover, there must be a factorization P=z(z-u)Q with 0<|u|<1, Q exterior of degree four, q0 nonzero and c=|q1|/|q0| satisfying 12/5<c<=4. Necessary inequalities are |u|(3A+2B)<2A and (8-2c)B<(c^2-6)A. This follows by excluding the certified simple-zero, critical-origin, medium-fifth, balanced-fourth, relative-zero, fixed and adaptive quotient-ratio regions plus the R37 compiled three-sparse-tail theorem. This is a reduction of the remaining case, not a proof that the remaining region is empty. Subsequent work must exploit the all-fiber hypothesis to rule out violations in this region.

### Verification
83 Lean sources, 338 audit declarations scheduled. 4,308 trivalent row comparisons, 11,800 degree-ten zero-pair comparisons, 1,955 adaptive numerical localization comparisons; 18,063 new, 1,497,794 cumulative counted checks. Full arithmetic subprocess exit 0 (33.16 seconds); 13 simulated build-flow tests passed independently. Streaming execution rejected; foreground verifier timed out after arithmetic and the build-control PASS line. No Lake in this environment; no kernel certification of R38. No warning suppression or forbidden proof shortcuts. Arithmetic samples are not multivalence certificates.

## Revision 39 — iterated polar budget and zero-fiber localization

Host R38: 83 Lean sources, 1,497,794 exact comparisons, 13 simulated build checks. FourNearDegree, TrivalentSeven and ZeroPairTen compiled without warnings. The global degree <= p+4 theorem for p>=4 now has compilation confirmation. The full audit remains blocked by the single SexticCounterexample tactic-scoping defect, repaired in this revision by a multiline substitution and exact hz.

### Iterated exterior polar budget

Let S = d Q - z Q', d=deg Q, with Q exterior. If for positive j, |s_j| <= choose(m+j,j)|s_0|, then |q_j| <= choose(m+1+j,j)|q_0|. If d <= m+1+j, the ordinary exterior binomial bound suffices. Otherwise j<d and s_j=(d-j)q_j, s_0=d q_0. The already established polar_choose_comparison with top m+j gives d choose(m+j,j) <= (d-j)choose(m+j+1,j). Divide by the positive d-j. The iteration terminates at an exterior polynomial of degree <= m+1; its usual binomial bound is dominated by choose(m+j,j) for j>=1. Zero-degree intermediate polynomials are handled directly. Hence after r polar steps, if the final degree is <=m+1, every positive coefficient of the original Q satisfies |q_j|<=choose(m+r+j,j)|q_0|. For P=X^p Q at most p-valent, exteriority follows from saturation; the diagonal Goodman target is choose(2p-1+j,j). Therefore m+r<=2p-1 suffices, with no original degree cap. This extends the single-polar gap theorem to multiple removed leading terms. A concrete structural family is a low-degree core of degree <=m+1 with r nonzero terms at arbitrary higher indices; polar iterations remove successive leading terms. The Lean theorem uses the actual final polar degree, not a separately formalized characterization by coefficient support.

### Trivalent zero-fiber progress

If P=X Q, Q exterior of degree <=8, then at n=4 use the third Newton estimate 6|q_3|<=2d|q_0|+(3d+16)|q_1| if |q_1|<=4|q_0|; otherwise the binomial bound 56|q_0| suffices. At n>=5 all exterior binomial weights are <=70, which is D(3,1,5). This proves the candidate complete trivalent Goodman rows for this structural class through degree nine, without requiring independent valence. In degree seven, if P=X(X-u)Q and Q exterior of degree five, the R35 Newton ratio estimate for c=13/4 gives 6|a_4| <= (2c^3+10)A+(3c^2+15)B <=84A+84B+36C. The alternative condition |u|>=25/37 gives U<=37A/25, and the fourth Newton bound 6|a_4|<=50U+40B+10A <=84A+40B. The tail rows follow from TrivalentSeven under the actual at-most-three-valence hypothesis. The triple-zero-fiber case and unrestricted trivalent degree seven remain open.

### Sextic fourth-row localization

For P=X(X-u)Q and exterior quartic Q, U=|q_0|, A=|a_1|=|u|U, B=|a_2|. Ordinary exterior estimates imply U<=B+4A and |a_4|<=6U+4A. When |u|<=1/7, 28A<=4U; hence 6U+4A<=16A+10B. Combined with the previous relative-zero fourth-row theorem, a fourth-row violation with u nonzero requires 1/7<|u|<2/3. This is a further exclusion, not a solution of the remaining sextic problem; the third-row problem is not settled by the small-radius inequality.

### Local verification

33,383 new exact comparisons (3,240 polar budget steps, 17,397 iterated sparse polar comparisons, 7,722 simple-zero trivalent rows, 4,394 trivalent pair comparisons, 630 small-radius fourth rows). Cumulative 1,531,177. All checks passed in three batches, and all thirteen build-flow checks passed independently. Combined verifier timed out after manifest check, Lake unavailable; eight new declarations remain unverified. These tests are finite arithmetic regression checks, not multivalence certification. No changes to warning policy, toolchain, build architecture, or assumptions of prior theorems.

## Revision 40 — cubic weight growth and two remaining first-row regions

R39 host: full PASS, 346 declarations audited, 86 sources, 1,531,177 exact comparisons, 39.84 s build, no diagnostics. R40 starts from this certified baseline.

### Arbitrary-degree four-adjacent-tail polynomials

For p>=4, 1<=k<=p, n>=p+2, write s=n-p, x=n-k, y=n+k, v=n+p+1. Then s>=2, x>=s, y>=s+5 and v>=s+9. Since (x+1)(x+3)<=x^2+6x, s(x+1)(x+3)<=(s+6)x^2; also (s+6)(y+1)<=(s+9)y<=vy. Thus s(x+1)(x+3)(y+1)<=vx^2 y. Combined with the certified D target recurrence, this propagates D(p,k,n)>=(n-k)(n+1-k)(n+2-k)/2 by induction. The base n=p+2 follows from three times the certified first-row four-factor weight: setting r=p+1-k, the difference from (r+1)(r+2)(r+3)/2 is 6(r-1)>=0. For effective degree q+4, q>p, set r=q+1-k>=2, K=r(r+1)(r+2)/6, V=r(r-1)/2. The first four-root row K+V+4r-1 is dominated by r(r+1)(r+2)/2 (difference (r-2)(2r^2+7r-3)/6). The second row 3K+2V+3r is dominated by (r+1)(r+2)(r+3)/2; the third and fourth follow from monotonicity. Apply the certified envelope at valence q, and remove zero intermediate coefficients in the finite sums. This gives the candidate full Goodman inequalities for P=sum_{k=1}^p a_k z^k + sum_{j=N-3}^N a_j z^j, N>=p+4, p>=4, with actual at-most-p-valence. N=p+4 is the already certified theorem. No upper total degree bound, but the sparse tail restriction is essential. The unrestricted degree-p+5 problem is not solved.

### Refined sextic fourth-row localization

For P=X(X-u)Q with exterior quartic Q, write U=|q0|, A=|a1|, B=|a2|. The certified fourth Newton estimate is 6|a4|<=32U+28B+8A. Hence 4U<=11A+4B suffices for the fourth Goodman inequality, in particular |u|>=4/11 because A=|u|U. Separately, the ratio Newton estimate with c=7/2 gives 6|a4|<= (375/4)A+(195/4)B <=96A+60B. Thus a fourth-row violation requires |q1|>7U/2 and 1/7<|u|<4/11, and 11A+4B<4U. This improves the certified R39 upper radius 2/3 and the R38 combined ratio lower threshold 12/5 specifically for row four. No claim that the remaining region is empty; the third row remains unresolved.

### Trivalent degree-seven saturated triple region

For P=X(X-u)(X-v)Q with exterior quartic Q, set S=|u+v|, T=|uv|, U=|q0|, A=|a1|, B=|a2|, C=|a3|. The exact first four coefficients give A=TU, S U<=B+cA under |q1|<=cU. Newton's second identity yields 2|q2|<=(c^2+d)U for exterior quotient degree d. Choose c=13/10, d=4, e=569/200. Thus |q2|<=eU, |q3|<=4U, U<=C+cB+(c^2+e)A. Consequently |a4|<=cU+e S U+4A <=cC+(c^2+e)B+(c^3+2ce+4)A, dominated by 14A+14B+6C. All later rows use the certified trivalent degree-seven tail theorem with at-most-three-valence. This is a restricted candidate theorem, not full trivalent degree seven.

### Local verification

New exact checks: 3,960 cubic recurrence cross checks, 3,960 cubic weight comparisons, 9,900 four sparse rows, 9,052 fourth-region comparisons, 15,337 triple-zero comparisons, total 42,209. All prior and new arithmetic functions ran successfully in three batches (15.189, 13.468, 5.885 seconds; combined 34.542 s), and 13 build-flow checks passed independently. 89 Lean sources, 357 scheduled audit declarations. Source and patch reconstruction validated. The local combined verifier was not rerun, because Lake is not available and earlier combined executions timed out; the separate tests do not certify the Lean proofs. The host build is required. No warning suppression or shortcuts. Exact samples are not multivalence certificates.


## Revision 41 — five-factor envelope, critical centers and crossing obstructions

Host R40: PASS, 89 sources, 357 audited declarations, 1,573,386 arithmetic checks, 13 build-control checks, 85.15 s incremental build, 84 unchanged artifacts. All new R41 Lean declarations are candidates pending host verification.

- `FiveNearDegree.lean`: explicit five-factor paired-block rows with quartic moment H. For r=p+1-k, H=r(r+1)(r+2)(r+3)/24, K=r(r+1)(r+2)/6, V=r(r-1)/2. Row weights are H+K+7V+2r+1, 4H+3K+4V+3r, 6H+3K+V+r, 4H+K, H. The first-row identity r D(p,k,p+1)=2k choose(2p+1,r-1) gives first-row domination for p>=6. For r<=5 use choose(13,r-1) and k>=7-r; for r>=6 use choose(2r+1,5), and the polynomial difference expanded in r-6 with nonnegative coefficients. The target recurrence gives D(p,k,p+2)>=6D(p,k,p+1) for p>=6. These comparisons yield a candidate theorem for every row and degree<=p+5, p>=6, with no additional coefficient hypotheses, and counterexample degree >=p+6.
- `FiveNearTail.lean`: for p=4,5, the remaining rows n>=p+2 of degree p+5 are dominated by the same envelope, using exact finite row evaluation. Combined with the general theorem and prior degree range this gives a candidate tail theorem for all p>=4, degree<=p+5, n>=p+2.
- `CriticalCenter.lean`: actual affine polynomial composition, its evaluation, degree cap, normalization, valence, and first-coefficient derivative identity. A saturated local jet at any admissible disk center has the original-degree exterior binomial envelope. In particular at every critical center of a bivalent sextic the normalized coefficients b_3,b_4,b_5,b_6 are bounded by 4,6,4,1 times |b_2|. This is a necessary all-center constraint, not yet an origin-row proof for arbitrary sextics.
- `RealCrossings.lean`: a general valence budget for disjoint strict level crossings on an injective curve on which the values are real, using the intermediate value theorem. The explicit f(z)=z(z-1/4)(1+z)^4 is excluded from the bivalent class by crossings of the level 1/256 in (-3/4,-1/2), (-1/2,0), and (0,1/2). Its zero fiber alone has two interior roots, with the remaining four roots at -1. Its coefficients are (-1/4,0,5/2,5,15/4,1), giving row-three and row-four violations of 5/4 and 4 as target bounds. These coefficient comparisons were checked in exact rational arithmetic; the Lean declaration certifies non-bivalence once compiled, not a counterexample to Goodman.

Local verification: 93 Lean sources matched manifest; 24 new declarations scheduled for audit (381 total). 14,191 new arithmetic comparisons and all prior arithmetic tests passed, 1,587,577 total, in three independent batches (16.07, 10.32, 10.85 s). 13/13 build-control tests passed. The combined verifier was not run, because batch execution avoids its prior timeout and Lake is not installed in the local environment. No new kernel verification is claimed. The user's normal incremental build command remains `python -X utf8 verify_build.py`. The general conjecture remains open.


## Revision 42 — repair R41 and close balanced low-valence first rows

Host R41: FAIL (181.35 s); all arithmetic and build-flow checks passed; 89 unchanged project artifacts and four absent. Last certified revision remains R40 (89 sources, 357 audited declarations).

- Repair RealCrossings by projecting the complex equality to its real part and splitting hypothesis normalization from goal normalization to avoid acting on an already closed goal. Repair FiveNearDegree by retaining the original binomial equality in the arithmetic normalization and using the positive-factor multiplication order equivalence. No warning suppression or proof shortcuts.
- FiveNearTail adds exact envelope-minus-target first-row deficits (64,5,-6,-3) for p=4 and (54,-59,-57,-23,-5) for p=5. Hence the corresponding weighted initial-jet balance conditions close the first row, and with the existing tail/degree results give conditional all-row theorems. These are not unconditional proofs for p=4,5.
- RealCrossings generalizes the aligned sextic obstruction to z(z-u)(1+z)^4 for 0<=u<=1/4, using the same three crossings of 1/256. This excludes an entire parameter interval rather than a single test polynomial.
- Audit schedules five additional declarations (386 total); source count remains 93. Replayed R41 arithmetic group (14,191 comparisons) and R42 group (7,402 comparisons: 3,750 deficits, 2,881 balance implications, 771 crossing checks). Earlier groups and build-flow tests passed on the R41 host; not rerun locally. Expected cumulative count: 1,594,979. Changed source hashes and audit list consistency checked; full project source validation and Lean build require the existing host checkout. No new kernel proof claimed.

Apply over R41, then run `python -X utf8 verify_build.py` with the existing shared Lean packages and incremental cache. The conjecture remains open.


## Revision 43 — warning repairs, six-factor finite-valence rows and robust crossing

Host R42: Lake exit 0; 93/93 Lean artifacts present, 6 updated, 87 unchanged; 237.20 s build. All exact arithmetic and 13 build-flow checks passed; strict verifier rejected linter warnings in RealCrossings and FiveNearDegree. R42 mathematical declarations compiled and audit output reports only the standard axioms. R40 remains last strictly accepted revision. R43 removes reported unreachable omega/unused right branch and unnecessary sequence focus; no suppression, toolchain changes or forced recompilation. R43 candidate declarations require host kernel verification.

- Six-exterior paired-block envelope: four prefix steps, one two-exterior block, four restoration steps. On basis jets at p=6,7,8 its six row weights are compared against exact Goodman weights. All six rows at p=8, degree <=14, are dominated; at p=6 degree <=12 and p=7 degree <=13 all n>=p+2 rows are dominated. First-row deficits respectively (473,-72,-181,-104,-32,-6) and (74,-1100,-1138,-662,-246,-57,-8); each nonpositive weighted deficit is sufficient for every row. This is finite-valence, not an arbitrary p>=8 theorem. A local heartbeat budget is raised for the five finite-weight proofs, not a linter change.
- New exact counterexample localization for p=4,5 and degree <=p+5: any violation requires exact degree p+5, n=p+1, and the strict complement of the R42 balanced condition.
- Robust real-diameter obstruction: for 0<=u<=4/11, the model x(x-u)(1+x)^4 has alternating strict signs relative to 1/256 at -3/4,-1/2,0,1/2, even under independent perturbations of magnitude <=1/2048. Any continuous real restriction with those four errors <1/2048 therefore forces three distinct interior common-fiber points. This excludes the aligned family throughout the earlier fourth-row radius interval, and a real-valued perturbation class; it does not exclude arbitrary complex perturbations or the whole remaining sextic region.
- 9 additional named audits (395 total), 93 sources unchanged in count. Replayed R42 group (7,402); new tests passed: 126 exact basis weight comparisons, 9,477 exact jet comparisons, 12,336 perturbation crossing comparisons, total 21,939 new; expected cumulative 1,616,918. Earlier groups and build-flow tests passed on R42 host, not rerun locally. Changed file hashes and audit-list consistency checked. Local full checkout and Lake unavailable; host must establish zero-warning build and complete axiom audit.

Apply over R42 using the existing dashboard; run `python -X utf8 verify_build.py`. No new kernel verification or general conjecture proof claimed.


## Revision 44 — seven-factor finite-valence rows, general six-weight comparison, boundary crossing

Host R43 strictly passed: 93/93 Lean modules, 5 rebuilt and 88 preserved, 190.97 s Lake wall time, all exact checks, 13 simulated build-flow checks, 395 named declarations using only standard Lean axioms, zero warnings/errors. R43 is the certified baseline. R44 candidates await host kernel verification.

- The paired-block envelope proves candidate all-row bounds for p=9, degree <=15 and <=16. For p=8, degree <=15, all n>=10 are covered; n=9 is covered if 3041 A1 <= 2486 A2 + 3714 A3 + 2596 A4 + 1180 A5 + 360 A6 + 71 A7 + 9 A8, where A_j=|a_j|. The only remaining p=6 degree<=12, p=7 degree<=13 and p=8 degree<=15 counterexample regions are localized to the exact maximum degree, n=p+1, and strict complement of their balanced inequalities.
- Six closed-form weight polynomials in R=p+1-k were derived from the basis-jet prefix/restore envelope. For p>=10 the first is bounded by the first Goodman target via choose_six_real and d_first_choose_previous. The second target is at least ten times the first; each of the remaining five envelope weight polynomials is at most ten times the first. The resulting general polynomial weight domination is implemented as candidate Lean lemmas. The general identity connecting the closed-form weights to pairBlockEnvelope has been checked exactly for finite basis jets but is NOT yet a Lean theorem. Consequently this revision does not claim the degree<=p+6 Goodman result for arbitrary p>=10; it separates the missing identity from the weight-comparison obligation.
- The strict crossing budget is extended to permit boundary endpoints, requiring only the open interval image to lie inside the disk. For any continuous real restriction g with g(-1)=g(0)=0, g(-1/2)>0 and g(t)>0 for some 0<t<1, the level min(g(-1/2),g(t))/2 has three distinct interior preimages. In particular the entire aligned family z(z-u)(1+z)^m is excluded for 0<=u<1 and natural m>=1. More generally replace (1+x)^m by any continuous real factor q with q(-1)=0 and q(-1/2), q((1+u)/2)>0, retaining real-axis evaluations. This does not cover arbitrary complex perturbations or the unrestricted sextic region.
- 16 additional named audits (411 total), 93 Lean sources (no new files), strict checker retained. Replayed R43 group: 21,939 comparisons. R44 exact checks: 173 finite six/seven-factor weights; 4,830 closed-form six-factor identities; 9,300 uniform weight comparisons; 6,561 balanced jet identities; 9,216 full-radius crossing checks; 30,080 new comparisons in total, expected cumulative 1,646,998. The full R43 suite passed on the host; the earlier groups were not repeated locally. Changed file hashes and audit names validated; local full checkout and Lake unavailable.

Apply this incremental ZIP on top of R43, preserving all existing files, toolchains, packages and compiled artifacts. Run `python -X utf8 verify_build.py`. No new kernel verification or unrestricted conjecture proof claimed.


## Revision 45 — repair R44 and connect six-factor envelope to arbitrary valence

R44 host: arithmetic and build-flow checks passed; RealCrossings compiled; FiveNearDegree failed at line 421 on an unreduced match in sixPairWeight. R43 remains the last strictly accepted revision (395 audited declarations). R45 explicitly changes the goal to the polynomial expression before nlinarith, preserving the statement and existing positivity certificate. R44 proof changes are otherwise retained.

- Fifth rising Horner moment J: coefficient weight r(r+1)(r+2)(r+3)(r+4)/120 with r=p+1-k. Six rows of the paired-block envelope are J+H+15K-17V-10W-M, 5J+4H+11K-6V-5W, 10J+6H+5K-V-W, 10J+4H+K, 5J+H, J. Here M,W,V,K,H are the existing mass and moments. The proof uses the five-block recursion on a prefix jet, explicit backward prefix differences for the low row, and zero support beyond the tail. The six_pair_block_sum theorem connects these expressions to the sixPairWeight polynomial sums for arbitrary normalized jets. The new candidate all-row degree<=p+6 theorem for p>=8 combines the general p>=10 weight domination with the p=8 and p=9 cases. A candidate strict violation then requires degree>=p+7. All are awaiting actual Lean checking.
- Real diameter alternating sample lemma: g(-1)<w<g(-1/2), g(0)<w<g(1/2) force three distinct interior points. Apply with w=1/128 to z(z-u)(1+c*z)^4 for 0<=u<=4/11 and 3/4<=c<=1. The repeated exterior root -1/c can be strictly outside the disk, up to modulus 4/3. This does not establish general complex sextic coefficient bounds.
- 8 new named audits, 419 total planned; 93 Lean sources. Replayed 30,080 R44 checks and passed 42,100 new exact comparisons (456 fifth-moment, 5,472 signed-jet row identities, 19,272 general valence weights, 16,900 exterior-root crossing comparisons). Expected cumulative 1,689,098 based on prior revision totals. Lake and full checkout unavailable locally. Changed source hashes and audit-list consistency checked; no full manifest/kernel verification locally. Preserve all unchanged modules, strict linters and shared dependencies.

Apply directly over R44 and run `python -X utf8 verify_build.py`. No unrestricted Goodman conjecture proof claimed.


## Revision 46 — cumulative six-factor repair and independent exterior-root obstruction

The supplied GitHub Actions log ran R44 (commit e20659bb4951d2fb6cbfb9a46d152aa5eb136de8), not R45. It reproduced the previously reported unreduced match failure at FiveNearDegree:421; R45 remains unverified. R46 is cumulative over R44 and R45; last strictly certified revision is R43. The R45 explicit goal reduction is retained. Split the large-radius six-factor estimate into the nonlinear binomial gap estimate and final linear comparison. All R45 candidate six-factor identities and degree-p+6 rows are retained without weakening.

New: for any continuous real q, 0 <= u <= 4/11 and q(-1) <= 1/256, q(-1/2) >= 1/16, q(1/2) >= 1, the real restriction x(x-u)q(x) has three distinct interior preimages of 1/128. The four-product monotonicity lemma then gives the obstruction for z(z-u) product_j(1+c_j z), each 3/4 <= c_j <= 1 independently. The exterior roots may be distinct and each lies in [-4/3,-1]. This does not exclude arbitrary complex configurations. Three new audited declarations (422 scheduled).

Local exact checks: replayed R45 group (42,100); R46 passed 579 exact six-factor gap checks, 1,875 independent-factor sample bounds, and 42,500 crossings (44,954 new). Earlier groups were not rerun locally. Lake and full project checkout unavailable; no new kernel certification claimed. The patch includes full cumulative changed source files and manifest, not a delta requiring R45. Apply with existing incremental dashboard and verify_build.py. Archive-level UTF-8 Git commit comment begins AIMATH-COMMIT: and describes both the cumulative mathematical changes and new proof repair.


## Revision 47 — repair real crossing proof; reuse six-factor sums; conjugate exterior pairs

R46 cloud commit 784104b5c60662e2f31a16712634c8b466347ba9 compiled FiveNearDegree and FiveNearTail (13 s and 650 s), including the general degree <= p+6 theorem for p>=8. RealCrossings alone failed (four errors in aligned_exterior_sextic_not_bivalent), blocking the final audit and root target; 90 of 93 modules built, 821.50 s wall time. All exact checks and 13 simulated build-flow checks passed. R43 remains the last full strict PASS.

Repair aligned repeated-exterior-root proof by constructing the real-restriction equality and all three sample inequalities explicitly, then calling the generic continuous factor criterion with all arguments. Preserve its statement. Add two conjugate quadratic factor lemmas: for 31/32 <= a <= 1 and a^2 <= b <= 1, the real quadratic 1+2ax+bx^2 has q(-1) in [0,1/16], q(-1/2)>=1/4, q(1/2)>=1. Consequently the product of two such independent factors excludes bivalence for z(z-u) times that product when 0 <= u <= 4/11. This covers genuinely nonreal conjugate exterior root pairs, not arbitrary complex sextics.

Reuse the compiled six_pair_block_sum for finite six-factor rows at p=6,7,8,9. For seven-factor rows at p=8,9 split one restore into two six-factor terms on the prefixed initial jet. Rewrite the interior terms with the same sum identity; only the edge terms retain direct expansion. Theorems are unchanged, and no new dependency or heartbeat increase was introduced. This targets the 650-second FiveNearTail build; speedup is not measured until the next real build. New general corollaries cover all n>=p+2 for p>=6 and degree<=p+6, and all n>p for p>=6 with a1=0. Four new audited declarations, 426 scheduled.

Local exact tests replayed R46 (44,954) and passed R47: 3,120 split-envelope and six-weight identities, 178 finite six-weight comparisons, 324 quadratic sample bounds, 78,732 conjugate-sector crossings (82,354 total). Full checkout and Lake unavailable locally, so changed Lean proofs require kernel verification. Earlier exact groups were not rerun locally. Archive-level UTF-8 commit message verified before upload.

## Revision 48 — seven/eight-factor finite coverage and adaptive real crossings

R47 is the latest fully certified checkpoint: 93 Lean modules, 426 axiom audits, 87 unchanged project artifacts, no warnings or errors, and the full exact suite passed. Its local wall time was 1187.06 s; FiveNearTail was 54 s (R46 cloud: 650 s), while FiveNearDegree and RealCrossings were 720 and 714 s. Cross-machine timings are not controlled benchmarks.

### Paired-block track

- `valence_10_degree_17_goodman_all`, `valence_11_degree_18_goodman_all`, `valence_11_degree_19_goodman_all`: new candidate all-row theorems on normalized at-most-p-valent polynomials, including all indices above the degree. They reuse the R47 certified six-factor sum via one or two prefix/restore stages. At eight factors the two-stage split is E6(n-2)+2 E6(n-1)+E6(n) applied to the twice-prefixed initial jet. The finite basis coefficients all satisfy the exact Goodman comparisons.
- `sevenPairWeight` and five supporting theorems establish candidate uniform domination for p>=20. With r=p+1-k, its first weight is r^6/720+7r^5/240+215r^4/144+3r^3/16+1081r^2/180-103r/60+1. The first-row comparison uses the seventh binomial coefficient and a nonnegative shifted-polynomial gap for r>=10; small r use choose(17,r-1). Subsequent weights are at most twenty times the first, and the second Goodman row is at least twenty times the first for p>=20. The exact general seven-factor envelope identity is not yet formalized in Lean, so these uniform comparisons are not a degree-p+7 theorem.
- Mathematical identity target for a future Lean proof: with binomials outside their natural range interpreted as zero, set J=choose(r+5,6), H=choose(r+4,5). For i=1,...,7 the seven-factor basis weight is choose(5,i-1)*(J+H)+choose(5,i-2)*J+sum_{s=i}^5 choose(5,s)*choose(r+i-s+3,4). This follows by applying five prefix operations, using the paired base at p+1,p+2, then five restore operations. For p>=4, all contributing lower indices are nonnegative. The seven polynomials are expansions of this formula; exact finite identity tests support it, but the arbitrary-valence Lean bridge remains outstanding.

### Nonzero-fiber track

`real_adaptive_samples_not_bivalent` replaces a fixed crossing level by the midpoint between the maximum of the two low samples and minimum of the two high samples. `real_factor_ratio_samples_not_bivalent` exploits q(-1)<=1/64, q(-1/2)>0, q(-1)<=(4/25)*q(-1/2), and q(1/2)>=1, for 0<=u<=4/11. `conjugate_quadratic_ratio_samples` and `wider_conjugate_pair_exterior_sextic_not_bivalent` then permit independent reciprocal conjugate pairs satisfying 15/16<=a,A<=1 and a^2<=b<=1, A^2<=B<=1 (previously 31/32). This is an exclusion in a real-coefficient sector, not an unrestricted complex sextic proof.

No certified theorem statement is changed. Only FiveNearTail, RealCrossings, and Audit are edited among Lean modules, preserving FiveNearDegree and other unchanged module sources. New local heartbeat allowances apply to new computationally intensive proofs. The full Goodman conjecture is open. New Lean code remains pending kernel verification; local environment has no Lake and only the changed files, not the complete project checkout.

Local verification: the complete exact arithmetic suite, including all earlier revision groups and 131,527 new R48 checks, passed (exit 0). The 438 audit names and all changed manifest hashes were checked; new Lean proofs still require kernel verification.


## Revision 49 — general seven-factor envelope and mixed exterior-root exclusions

R48 host strict PASS: 93 Lean modules, 438 declarations audited with only standard axioms, 89 unchanged compiled artifacts, all exact tests and 13 simulated build-flow checks passed, 1341.73 s build wall time. Commit comment extraction succeeded. The finite valence-10 degree-17 and valence-11 degree-19 theorems, uniform seven-factor weights for p>=20, and adaptive wider conjugate-pair obstruction are now certified. The full conjecture remains open.

New `SevenNearDegree.lean` develops the sixth rising Horner moment L, the seven-factor row identities, the normalized coefficient-sum identity, and the candidate general theorem `polynomial_degree_le_p_add_seven_goodman_large` for p>=20 and degree<=p+7. It uses the R48 certified seven-factor weight domination and R47 six-factor row identities, and adds the counterexample degree lower bound p+8. For M,W,V,K,H,J as previously defined and L the sixth rising moment, the seven rows are:

1. L+J+31H-49K+31V+22W+M
2. 6L+5J+26H-23K+8V+7W
3. 15L+10J+16H-7K+V+W
4. 20L+10J+6H-K
5. 15L+5J+H
6. 6L+J
7. L

The low edge is 16H-32K+24V+16W+M, from four restorations of the five-prefixed initial jet; the high edge is zero. All interior terms reuse the six-factor rows applied to one prefix. The remaining valences 12 through 19 are not included in the new uniform theorem.

New `MixedExteriorCrossings.lean` uses the certified adaptive real factor ratio criterion. For c in [2/3,1], the linear reciprocal factor satisfies 0<=1-c<=1/3, 1-c/2>=1/2, 1+c/2>=1, and 1-c<=(1/2)(1-c/2). Four real factors then satisfy the quartic boundary cap 1/81 and ratio cap 1/16. Two such real factors combined with one conjugate pair satisfying 15/16<=a<=1 and a^2<=b<=1 satisfy boundary cap 1/72 and ratio cap 1/10. Both are within the certified caps 1/64 and 4/25, and exclude bivalence for z(z-u) times the quartic, 0<=u<=4/11. Real exterior roots can lie in [-3/2,-1], instead of [-4/3,-1]. This is not an arbitrary complex-coefficient result.

The two research tracks are in new leaf modules imported by Audit, preserving every existing mathematical source file and its compiled artifact where Lake's incremental cache permits. Audit imports and audit list extended; 95 sources, 446 scheduled audits. Existing theorem statements, dependency pins, warning policy and build logic unchanged. Local arithmetic replay: R48 131527, R49 139148 new exact checks (592 sixth moment identities, 8288 signed row identities, 9303 uniform comparisons, 65 linear bounds, 84500 mixed-root and 36400 wider-real crossing comparisons). Earlier groups passed on the host and were not rerun locally. Lake and full checkout unavailable locally; new proofs are candidates pending real Lean verification. Changed manifest hashes and exact ZIP comment checked.


## Revision 50 — cumulative R49 overlay and uniform seven-factor threshold

The latest host run is a repeat of certified R48, not a test of R49: no patch entry, 93 unchanged artifacts, 438 audited declarations, strict PASS in 514.34 s. R50 includes both R49 leaf modules and all R49 changes to the manifest, audit, verifier and arithmetic suite, so it can be applied directly over R48 (or R49). Extract into the existing root; preserve .lake and the dependency configuration. R49 was uploaded with the correct SHA-256 but the reason the dashboard did not apply it is not established.

New SevenNearUniform.lean replaces the large-valence-only first-weight comparison with a p>=12 comparison: the small-index binomial branch uses r+k>=13 instead of 21, with the same certified large-r polynomial gap. For 1<=R<=20, all six tail weights are at most ten times W1(R). The six polynomial certificates express 720*(10*W1-Wi) as nonnegative combinations of powers of R-1 and (20-R) times such powers. For 12<=p<20, combine these with the certified second-row ratio D(p,k,p+2)>=10*D(p,k,p+1); for p>=20 use the certified R48 uniform comparison. Applying R49's seven-factor sum gives all rows at p>=12, degree<=p+7. The existing certified finite p=9,10,11 theorems close the gap to p>=9. Candidate counterexample degree lower bound p+8 now holds for every p>=9. R49's envelope proof is still awaiting actual Lean verification.

New AsymmetricCrossings.lean permits a>=7/8 for one conjugate pair and A>=31/32 for the other, with a<=1, A<=1, a^2<=b<=1, A^2<=B<=1, 0<=u<=4/11. The factors have boundary caps 1/4 and 1/16, and relative caps 2/3 and 2/9; product caps 1/64 and 4/27 meet the certified real crossing criterion. This is an additional region, not a replacement for the symmetric or mixed families. Arbitrary complex sextics remain open.

Only four new mathematical leaf modules (two from R49, two from R50) and Audit change relative to R48. All existing R48 mathematical files remain untouched. 97 Lean sources, 455 audit declarations. Local replay of R49 (139148 checks) and R50 (181492 checks) passed; earlier groups passed on host R48 and were not replayed here. Symbolic polynomial certificate expansions checked independently. Full checkout and Lake unavailable locally: all new R49/R50 Lean theorems remain pending kernel verification. No dependency changes, existing theorem weakening, or linter suppression.


## Revision 51 — eight-factor envelope and late-sample sextic obstructions

R50 passed strictly on the host: 97 sources, 455 axiom audits, 6 updated and 91 unchanged compiled artifacts, 652.11 s build wall time. Apply R51 directly over R50; no dependencies or existing mathematical files are changed.

`EightNearDegree.lean` adds the seventh rising Horner moment T and the eight-row paired-block identity from one restore of the certified seven-factor envelope. The first row is T+L+63J-129H+111K-49V-38W-M. For p>=12 the first weight is bounded by D(p,k,p+1) using a small r<=11 binomial comparison and a shifted degree-eight gap for r>=12. Tail weights are bounded by 12,20,35 times W1 on R<=19, R<=34, and all R>=1 respectively, matched to the second-target Goodman ratio. This yields the candidate degree<=p+8 result for p>=12, extended to p>=11 by the certified finite valence-11 degree-19 result. The counterexample degree lower bound is p+9.

`LateExteriorCrossings.lean` uses positive sample x=5/6 rather than 1/2. For 0<=u<=2/3, a continuous real q with q(-1)<=1/16, q(-1/2)>0, q(-1)<=q(-1/2)/5 and q(5/6)>=1 forces a triple fiber for z(z-u)q(z) under real restriction. Four independent real reciprocal factors c in [3/5,1] satisfy the criterion, as do two such real factors plus a conjugate pair with a>=15/16, a<=1, a^2<=b<=1. These cover exterior real roots in [-5/3,-1] and a larger interval of interior zeros, but not arbitrary complex sextics.

Local: 227193 new exact comparisons passed; 22 symbolic gap/certificate identities checked. Earlier arithmetic groups passed on host R50 and were not replayed locally. New Lean declarations require host kernel verification; Lake and complete checkout unavailable. Existing mathematical files preserved. No weakening, linter suppression, dependency changes or claimed full proof.

## Revision 52 — nine-factor degree coverage and complex phase localization

R51 strict PASS on supplied host log (2026-12-06): 99 Lean sources, all 475 axiom audits, 99 unchanged artifacts, 0 absent, 471.77 s build wall time. Full arithmetic suite including 227193 R51 exact comparisons and all 13 simulated build-flow checks passed. R51 is the latest certified checkpoint. Apply R52 directly over R51, retaining .lake and pinned dependencies.

`NineNearDegree.lean` introduces the eighth rising Horner moment U = sum binom(p+8-j,8) b_j. The nine-factor recurrence is obtained from the certified eight-factor recurrence via one prefix and one restore, including the exact low and high boundary terms. The first row is 351H-321J-209K+127L+M+T+U+71V+58W. The first weight is compared with D(p,k,p+1) for p>=15 by small r<=14 binomial bounds and a nonnegative shifted degree-nine gap; tail ratios are bounded by 15,20,35,70 for p in 15..19,20..34,35..69,>=70. The finite comparisons for p=12,13,14 complete the candidate uniform degree<=p+9 theorem for p>=12, yielding counterexample degree>=p+10. All proofs remain pending Lean verification.

`SexticPhase.lean` introduces the exact complex Euclidean norm-square identity and a phase-sensitive consequence of the already-certified fourth-row counterexample localization. For a factorization P=X(X-C u)Q, degree Q=4, exterior roots, Q(0) nonzero, r=|u| and z=u Q'(0)/Q(0), a strict fourth coefficient violation requires |z|>(7/2)r and |1-z|<1-(11/4)r. Squaring these inequalities gives Re z>(11/4)r+(75/32)r^2>(691/224)r since r>1/7, and |Im z|<1-(11/4)r. No real-coefficient assumption is used. These are necessary conditions, not an exclusion of the entire remaining region.

Local exact arithmetic: 432 eighth moment identities, 7776 signed nine-factor row/weight identities, 30618 uniform comparisons, 240 first-row gaps, 38875 tail-ratio comparisons, 35448 complex phase checks including 4067 nonvacuous samples; total 113389 new exact comparisons. 33 shifted polynomial certificate identities checked symbolically (including first-weight gap). Earlier groups passed on host R51 and were not repeated locally. The two new mathematical leaf modules preserve every previously certified mathematical file byte-for-byte; Audit is the only modified existing Lean module. Local Lake and full checkout unavailable; only changed hashes and audit names, Python syntax and ZIP integrity validated. No linter suppression, dependencies changed, or existing theorems weakened. The full Goodman conjecture remains open.

## Revision 53 — cumulative R52 plus tail comparisons and both-row phase localization

The supplied host log reapplied R51: zero changed/new, ten identical patch files, 99 unchanged compiled modules, 475 audited declarations, strict PASS, build wall time 366.20 s. R52 was not exercised. R53 therefore includes all R52 changes, so it is applicable directly over R51 or R52. No certified mathematical sources are edited.

`NearDegreeTailNine.lean` uses the R51 eight-factor and pending R52 nine-factor sum identities. Finite comparisons establish candidate tail coverage n>=p+2 for degree<=p+8 at p>=8 and degree<=p+9 at p>=10. Five exact-degree balanced theorems and their strict-violation localizations handle (p,degree)=(8,16),(9,17),(10,18),(10,19),(11,20). Each deficit is W_1(p+1-k)-D(p,k,p+1); the positive entries must outweigh the absolute negative entries for a strict violation. Exact-degree hypotheses are intentional: at lower degrees the associated balance need not imply a different envelope's balance. For all five pairs the higher rows are covered, so a strict violation requires n=p+1.

`SexticAllPhase.lean` applies the certified R39-era counterexample-region theorem and pending R52 normalized coefficient identity. Put r=|u| and z=u Q'(0)/Q(0). For either unresolved sextic row, the localization gives |1-z|<1-3r/2 and |z|=rc with c<=4. The strict adaptive inequality (8-2c)|a_2|<(c^2-6)|a_1| forces c^2>6. Hence |z|^2>6r^2; the norm-square identity implies Re z>3r/2+15r^2/8, |Im z|<1-3r/2 and r<2/3. No real-coefficient assumption is used. These are necessary conditions, not a proof of non-bivalence or the entire sextic theorem. The stronger fourth-row-specific conditions of R52 are preserved.

Local exact checks: R52 group 113389 replayed; R53 434 finite tail weights, 6048 exact deficit checks, 267207 complex-phase checks (44789 nonvacuous samples), total 273689. Only R52/R53 groups replayed. No Lake/full checkout available; all new Lean declarations pending kernel verification. No linter suppressions or dependency changes.

## Revision 54 — fix normalized coefficient rewrite and extend deep tails/complex cone

Host R53 applied successfully; all arithmetic checks passed, 103 sources matched, and NineNearDegree and NearDegreeTailNine compiled. Strict verification failed at SexticPhase line 49 (metavariable rewrite argument); SexticAllPhase was blocked. Last fully audited revision remains R51; R53 nine-factor and tail modules compiled but did not complete the full audit. R54 replaces the combined coefficient rewrite with explicitly typed identities for X*Q and C u*Q. No changes to NineNearDegree or NearDegreeTailNine.

NearDegreeDeepTail proves candidate degree<=p+7, p>=7, n>=p+2; degree<=p+8, p>=7, n>=p+3; degree<=p+9, p>=8, n>=p+3. It reuses the audited/compiled envelope sums and exact finite comparisons at the smaller valences. The missing-first-coefficient corollaries cover all n>p for degree<=p+8 at p>=9 and degree<=p+9 at p>=11.

SexticPhaseCone uses r=|u|, z=u Q'(0)/Q(0) and the necessary fourth-row constraints r>1/7, |z|<=4r, |1-z|<1-11r/4. For s=|z|, the polynomial g=s^2-5s/3+11r/2-121r^2/16 is nonnegative: if r<=1/6, g=(4r-s)(5/3-s-4r)+r(135r/16-7/6); otherwise g=(s-5/6)^2+(r-1/6)(11/2-121(r+1/6)/16)+7/576. Hence Re z>5|z|/6, restricting the phase to within arccos(5/6) of the positive real axis. The bivalent fourth-row counterexample theorem supplies the needed upper norm bound through its certified quotient-ratio localization. No real-coefficient hypothesis. The third row remains unresolved and the cone is only necessary, not sufficient.

Local R54 group: 431 finite tail weights, 19998 cone certificate checks, 163350 complex cone samples (22098 nonvacuous), total 183779. Prior arithmetic groups passed on host R53; no local full suite or Lean kernel build. All 11 new declarations and the repaired phase lemma require host verification. No changes to dependency pins or linters.


## Revision 55 — warning cleanup, deeper tail rows and sharp phase-radius bounds

R54 host Lake compilation completed successfully (105/105 modules, 6 rebuilt, 99 reused; 795.69 seconds). All 521 declarations appeared in the audit with standard axioms only, independently checked against the verifier allowlist. Strict acceptance failed on seven linter messages in SexticPhase, NearDegreeDeepTail and SexticAllPhase, not on mathematical proof errors. Remove the redundant ring after field_simp, substitute the known p=7 before enumerating k and i, and replace unnecessary sequence focus with semicolon in the convert proof. No linter suppression or theorem weakening. R51 remains the last zero-warning accepted revision; R54 mathematical results compiled and were audited.

NearDegreeFurtherTail: candidate unconditional bounds for deg P<=p+7 at p>=6 and n>=p+3; deg P<=p+8 at p>=6 and n>=p+4; deg P<=p+9 at p>=7 and n>=p+4; deg P<=p+9 at p>=6 and n>=p+5. Use compiled envelope sums and boundary finite comparisons. For a1=a2=0, extend all-row coverage to deg P<=p+7 at p>=7, p+8 at p>=8 and p+9 at p>=10. Lower degrees use existing theorems. No claims for the remaining low rows.

SexticPhaseRadius: for z=u*q1/q0 and r=|u|, triangle inequality gives |z|<=1+|1-z|. Fourth-row strict violation implies 7r/2<|z| and |1-z|<1-11r/4, so r<8/25, improving the certified upper endpoint 4/11. For either unresolved row use 6r^2<|z|^2, r>0, hence |z|>22r/9, and |1-z|<1-3r/2 to deduce r<36/71 instead of 2/3. Both estimates use arbitrary complex coefficients; they are necessary conditions, not full exclusion. The rational 22/9 is deliberately slightly below sqrt(6). The conjecture remains open.

R55 arithmetic group passed 132 deep-tail weights, 197 sparse weights, 110880 phase-radius samples (29777 fourth-row and 47233 either-row nonvacuous), total 111209. Previous full arithmetic suite passed on host R54. Local Lean and complete checkout unavailable; new proofs and warning fixes pending host verification. 107 source modules and 538 audit declarations scheduled.

## Revision 56 — initial-zero blocks and collective exterior-root crossings

Host R55 strict PASS: 107 source modules, 538 declarations audited with only standard Lean axioms, no warning or error, all arithmetic tests passed (111209 new R55 checks), 7 rebuilt and 100 reused; Lake wall time 58.32 s. R55 is the certified baseline.

NearDegreeInitialZero: all n>p for deg P<=p+7, p>=6, a1..a3=0; deg P<=p+8, p>=6, a1..a5=0; deg P<=p+8, p>=7, a1..a4=0; deg P<=p+9, p>=6, a1..a5=0; and deg P<=p+9, p>=9, a1..a3=0. The surviving envelope weights are compared exactly at the small boundary valences; lower degrees and larger valences use existing certified theorems.

SexticSumCrossings: for real 0<=u<=2/3 and real reciprocal parameters c,d,a,b<=1 with c+d+a+b>=7/2, exclude at-most-bivalence of z(z-u)prod(1+c_j z). Each reciprocal is at least 1/2, but need not be at least 3/5. For two real factors and a conjugate pair, use c,d,a<=1, a^2<=b<=1 and c+d+2a>=7/2, with the same u range. The deficits are nonnegative and sum to at most 1/2. Pair products are at most 1/16, triple products at most 1/216 via (s-1/3)^2(s+1/6)>=0. Hence q(-1)<=1/100, q(-1/2)>=1/16, q(5/6)>=1; the previously certified late common-fiber crossing theorem excludes bivalence. These are sufficient exclusions for specified factorizations, not a classification of all complex sextics.

Local R56 exact checks: 213 sparse envelope weights, 1326 pair-deficit and 23426 triple-deficit comparisons, 6006 real crossing and 18876 mixed crossing comparisons, total 49847. Previous complete suite passed on host R55. Local Lake and full checkout unavailable; new proofs pending kernel verification. No previously certified mathematical source changed; no linters or dependency pins changed. The unrestricted conjecture remains open.


## Revision 57 — repair initial-zero type mismatch, exact two-row deficits, broader collective crossings

Host R56 arithmetic suite PASS (49,847 new exact checks). SexticSumCrossings compiled successfully; NearDegreeInitialZero failed at line 115 because 7 <= p was supplied in place of 6 <= p. Fix the specific call with (by omega), retaining all statements. Last strict accepted revision R55 (107 sources, 538 audits). R56 build time 296.37 s, 107 unchanged artifacts, one updated, one absent; full audit blocked. Preserve SexticSumCrossings byte-for-byte.

NearDegreeTwoDeficits adds exact row bounds and counterexample localization for (p,degree)=(6,13),(7,15),(8,17),(9,18). In each case only n=p+1,p+2 can violate; the two corresponding signed envelope deficit conditions are computed exactly, and simultaneous balance suffices for all rows. The tail bounds use the compiled R54/R55 theorems. These are conditional coefficient bounds, not claims of unrestricted coverage at these degrees.

SexticCollectiveCrossings extends four real reciprocal factors c,d,a,b<=1 to sum>=3 (previous R56 >=7/2), using xyvw<=1/256 for nonnegative deficits with total<=1. Add two conjugate pairs with a,A<=1, a^2<=b<=1, A^2<=B<=1, a+A>=19/10. Both exclusions allow 0<=u<=2/3. The boundary product is <=1/100, midpoint product >=1/16, late positive product >=1, so the compiled R56 crossing theorem applies. These do not exclude arbitrary non-real factorizations. At a reciprocal parameter of zero the real-factor expression can have degree below six; the exclusion itself remains valid.

R57 new exact checks: 251 finite weights, 1024 deficit identities, 42504 real crossing samples, 31944 conjugate crossing samples, total 75723. Only R57 arithmetic group executed locally; the full previous suite passed on host R56. Lake and full checkout unavailable locally. 19 additional declarations; 111 Lean sources and 572 audits scheduled. No theorem statements weakened, linter suppressions, or dependency changes. Full Goodman conjecture remains open.


## Revision 58

R58 (R57 strict PASS): certified 111 sources, 572 standard-axiom audits, 5 updated/106 unchanged modules, 44.45 s build. New candidate results: exact-degree low-valence tails (3,9,n>=7), (4,10,n>=7), (5,11,n>=8), (4,11,n>=8), (5,12,n>=8), (5,13,n>=9); complete rows at these exact degrees under respective initial-zero blocks of lengths 2,3,2,3,4,4. The conjugate-pair reciprocal sum threshold improves to 93/50 from 19/10 using the ratio product bound for nonnegative deficits x+y<=7/50. All previously certified mathematical modules unchanged. Local exact checks passed; host Lean verification pending. Full conjecture remains open.


## Revision 59 — low-valence signed deficits and complex reciprocal dispersion

Host R58 strict PASS: 113 sources, 599 audits, zero warnings/errors, 4 updated and 109 unchanged artifacts, 660.94 s Lake wall time. Python arithmetic suite passed in 154.32 s. Verification cache reported no hits; this patch does not modify the dashboard's shared cache machinery.

NearDegreeSmallDeficits introduces 15 exact row balance bounds, six all-row balance theorems, and six necessary strict counterexample deficit regions for the exact degree/valence pairs (3,9), (4,10), (5,11), (4,11), (5,12), (5,13). Their unrestricted tails were certified in R58. Example: p=3, degree 9, n=4, the envelope deficit is 90|a1|+19|a2| (positive scale). For n=5 the balance is 86|a1|+7|a2|<=3|a3|; for n=6 it is 64|a1|<=41|a2|+18|a3|. These conditions are sufficient, not necessary for the Goodman inequalities themselves.

SexticReciprocalDispersion uses the exact four-point Euclidean identity sum_{i<j}|ci-cj|^2=4 sum_i |ci|^2-|sum_i ci|^2. The certified fourth-row first-moment condition implies |sum_i ci|>7/2 for normalized reciprocals satisfying Q.coeff 1=(sum_i ci)*Q.coeff 0, Q.coeff 0 !=0, and |ci|<=1. Hence every |ci|>1/2 and total pairwise squared dispersion<15/4. The normalized coefficient identity is an explicit hypothesis; no arbitrary complex factorization-to-crossing theorem is claimed.

Local new exact checks: 64 signed deficit weights, 8640 exact balance identities, 58905 reciprocal dispersion identities (64 nonvacuous), total 67609. Earlier suite passed on R58 host; not rerun locally. R59 adds 31 audited declarations in two independent modules; expected 115 Lean sources and 630 audits. Lean and the complete checkout are unavailable locally, so the new declarations await host verification. All R58 certified mathematical module hashes are unchanged. No theorem weakened, dependencies changed, or linters disabled. Full conjecture remains open.


## Revision 60 — first-balance reduction and reciprocal moment gaps

Host R59 strict PASS: 115 sources, 630 audits, zero warnings/errors, 4 updated and 111 unchanged artifacts, 526.03 s Lake wall time. Complete Python arithmetic suite passed (139.21 s). Cache reported zero hits and zero entries; shared dashboard cache is not modified by this project patch.

NearDegreeFirstBalance reduces the multiple R59 sufficient balance hypotheses to the first exceptional-row balance alone for exact-degree pairs (4,10), (5,11), (4,11), (5,12), (5,13). For each later signed deficit vector v there is a nonnegative rational lambda with v <= lambda * v_first componentwise. Nonnegative coefficient moduli then imply all remaining balance conditions. Five all-index theorems and five necessary first-deficit theorems follow. No claim that a positive first deficit by itself constitutes a Goodman violation.

SexticReciprocalMoments proves a bound |a-b|^2<7/4 for any selected pair of unit-disk reciprocal factors when |a+b+c+d|>7/2; a general unit-interval product lower bound; and the complex reciprocal product gap |abcd|>1/2 and second elementary symmetric gap |ab+ac+ad+bc+bd+cd|>33/8. The last follows from the square of the first moment and the norm triangle inequality. The coefficient transfer theorem gives |Q.coeff 2|>(33/8)|Q.coeff 0| and |Q.coeff 4|>(1/2)|Q.coeff 0| for a fourth-row sextic violation under explicitly supplied normalized first, second and fourth coefficient identities. These identities are not yet derived from arbitrary quotient factorizations by this module.

Local R60 arithmetic: 32 exact dual certificate entries, 10625 balance samples (154 nonvacuous), 28561 unit-interval product checks, 211876 reciprocal moment samples (487 nonvacuous), total 251094. R59 host passed earlier groups; not rerun locally. R60 adds 15 audit declarations in two independent modules. Expected 117 sources and 645 audits. Lean and complete checkout unavailable locally; all new proofs await host verification. Certified mathematical source hashes unchanged, no dependency or linter changes. Full conjecture remains open.


## Revision 61 — tenth-factor envelope and complex boundary concentration

Host R60 strict PASS: 117 sources, 645 audits, zero errors/warnings, 4 updated and 113 unchanged compiled artifacts, 360.49 s build wall time. Complete Python arithmetic suite passed (187.92 s); the shared dashboard cache still reported zero hits and zero entries.

TenNearDegree extends the certified nine-factor recurrence by one prefix and one adjacent-row addition. The ninth rising moment is the sum of binomial(p+9-j,9)*b(j). Ten explicit row polynomials and a coefficientwise sum identity are derived for p>=7. Exact finite comparison for p=14,15,16 gives all Goodman rows for degree<=p+10 in that range, including the previous degree<=p+9 cases. A strict violation in this valence range requires degree>=p+11. The sweep for p=17..50 is exploratory only; no uniform tenth-factor weight theorem is claimed.

SexticBoundaryConcentration derives sum |1-c_j|^2<1 when the aligned reciprocal first moment has real part>7/2, then |prod(1-c_j)|<1/16 by the pairwise square inequalities. The constructive unit alignment takes the conjugate direction of the first moment. Under the explicitly supplied normalized factorization and first-coefficient identity, a strict fourth-row sextic violation implies existence of a unit e with |Q(-e)|<|Q(0)|/16. This does not by itself prove a common-fiber obstruction or the general sextic theorem.

Local R61 arithmetic: 300 ninth moment identities, 6000 tenth-factor row identities, 450 finite weight comparisons, 11390 exploratory weight comparisons, 194580 boundary concentration samples (221 nonvacuous), total 212720. Only new group replayed locally. 16 new audited theorems in two independent modules, expected 119 Lean sources and 661 audits. Local Lean and full checkout unavailable; new proofs require host verification. No earlier certified mathematical sources changed, no dependency or linter changes. Full conjecture remains open.

## Revision 62 — uniform tenth-factor domination and full-polynomial boundary transfer

Host R61 strict PASS: 119 sources, 661 audits, zero errors/warnings, 4 updated and 115 unchanged compiled artifacts, 134.91 s build wall time. Complete arithmetic suite passed (179.72 s); independently checked the complete host axiom output against the R61 manifest. Shared dashboard cache still reports zero hits.

TenNearUniform extends the finite R61 theorem to all p>=14. For p>=17, use R=p+1-k. For R<=17 compare R times the first weight against 2(18-R) choose(35,R-1), and R times the later weights against 17 times that lower bound. For R>=18 use choose(2R+1,10), the nonnegative coefficients of the shifted polynomial certificate for the first weight, and nine certificates for W_i(R)<=R W_1(R). A new general second-target inequality D(p,k,p+2)>=p D(p,k,p+1) and target-index monotonicity close every later row. This gives a candidate degree<=p+10 theorem for all p>=14 and a degree>=p+11 necessary counterexample bound in that range, with no upper valence limit.

SexticBoundaryTransfer combines R61's small quotient boundary value with the certified radius lower bound and normalized first coefficient identity. If |e|=1, |u|>1/7, and |Q(-e)|<|Q(0)|/16, then |P(-e)|<|a_1|/2. The existential fourth-row application still assumes explicit normalized quartic factors and the first coefficient identity. This is a boundary localization, not a common-fiber contradiction.

New exact arithmetic checks: 4272 (170 small-distance certificates, 110 shifted polynomial identity checks, 3240 valence ratio checks, and 752 boundary transfers). Only the new group executed locally. 10 new audited declarations in two independent modules; expected 121 Lean sources and 671 audits. No earlier mathematical sources changed. Local Lean and full checkout unavailable; host kernel verification pending. Full conjecture remains open.

## Revision 63 — ten-factor exceptional input cutoffs and stronger conjugate crossing

Host R62 strict PASS: 121 sources, 671 audits, zero errors/warnings, 4 updated and 117 unchanged compiled artifacts, 436.38 s build wall time. Complete arithmetic suite passed (171.84 s). Shared verification cache reports zero hits.

TenNearCutoff proves an exact-degree theorem at p>=7 and degree p+10, with an explicit maximum exceptional input index per output row. For p=7 the cutoffs are 6,3,2,1; p=8: 6,2,1; p=9: 5,2; p=10: 4,1; p=11: 3; p=12: 2; p=13: 1; all omitted rows and p>=14 have zero cutoff. If all input coefficients through the cutoff vanish, the corresponding Goodman inequality follows. A strict violation must have a nonzero coefficient in the exceptional block. These are envelope-based sufficient conditions, not a characterization of actual counterexamples.

SexticQuarterCrossings extends the collective two-conjugate-pair exclusion from a+A>=93/50 to a+A>=11/6 for strictly positive u<=2/3. The new proof uses a quarter ratio at -1 and -1/2 and the strict gap u/4; the zero-radius endpoint is not claimed. The normalized first-coefficient identity follows from the supplied quartic factorization, so the boundary transfer no longer requires the separate identity hypothesis. The factorization itself and reciprocal norm bounds remain explicit hypotheses.

New exact checks: 9965. Only new arithmetic group executed locally. 15 new audited theorems; expected 123 Lean sources and 686 audits. No earlier mathematical modules changed. Local Lean and full checkout unavailable; host kernel verification pending. Full conjecture remains open.

## Revision 64 — repair cutoff and coefficient proofs; complementary conjugate scalar inequality

Host R63 exact arithmetic passed (153.16 s), including 9965 new checks. Strict build failed: TenNearCutoff combined normalization of a contradictory hypothesis and already-closed target, and SexticQuarterCrossings expanded coefficient multiplication into nested antidiagonal sums. 121 prior compiled modules unchanged, two absent, build wall time 36.89 s. R62 remains the latest strict certified revision.

Separate contradictory-hypothesis normalization from surviving weight comparison using all-goals sequencing. Replace coefficient expansion with the identity R(1+C(t)X)=R+X(C(t)R), and propagate coefficients zero and one through four factors. Existing theorem statements unchanged.

For real two-conjugate-pair parameters, let s=2(a+A). At 7/2<=s<=11/3 and 0<=u<=8/25, the normalized fourth coefficient is nonnegative and at most 2-us+s^2/4. The bound s+s^3/4<=1727/108<16 together with 16+s<=10s proves |b+B+4aA-2u(aB+Ab)|<=16u+10|1-us|. For s>=11/3 and positive u the R63 crossing criterion rules out bivalence. Combined theorem covers the large-first-moment real two-conjugate-pair scalar family in the fourth-row radius range. The connection to arbitrary complex exterior quartic factorizations and the unrestricted sextic rows remains open.

Local exact checks: R63 group replay 9965, R64 group 10207. Full arithmetic suite and Lean build not run locally. Expected 123 Lean sources and 689 audit declarations. All R62 certified mathematical modules remain unchanged. No dependency or linter changes.


## Revision 65 — localized Lean repairs and tenth-factor first-row deficits

Host R64: all arithmetic passed (156.32 s; 10207 new checks), TenNearCutoff compiled in 23 s, SexticQuarterCrossings failed with an unelaborated inline rewrite and ambiguous multiplier. 121 unchanged, one updated, one absent. Strict build failed (42.26 s). Latest full certification R62.

Repair the X-shift and C-multiplication rewrites with explicitly typed local equalities, following the compiled SexticPhase proof. Specify the real nonnegative multiplier 11/3 in the cubic certificate. Preserve every existing statement and the compiled TenNearCutoff file.

TenNearFirstDeficits adds exact signed first-row bounds, sufficient all-row balances and necessary counterexample regions at p=11,12,13 and exact degree p+10. The compiled cutoff module rules out all later output rows. Signed deficit vectors (positive means envelope exceeds Goodman weight), scale and primitive vectors: {11: (1, [1125660, 384654, 31552, -76533, -71170, -38717, -14952, -4213, -850, -119, -12]), 12: (1, [1637774, 145032, -514255, -602972, -432251, -230560, -95389, -30638, -7479, -1332, -164, -14]), 13: (1, [1400500, -1965291, -3267938, -3037930, -2108322, -1163421, -518980, -186699, -53338, -11754, -1906, -213, -16])}.

Local exact checks: replay R64 10207, new R65 3369. Expected 124 sources, 698 audits. Full suite and host Lean build pending. No dependency changes or linter suppression; full conjecture open.

## Revision 66 — packaging repair only

R65 host build failed at the source integrity gate, before arithmetic or Lean. Actual archive inspection found two stale manifest entries: tests/exact_checks.py and verify_build.py. Recompute all included controlled-file hashes after final edits. Keep all R65 mathematical files and tests byte-identical. Aggregate strict integrity diagnostics and test missing/modified detection. No new mathematical results; R62 remains the latest strict certification, R64 cutoff module compiled. R64 and R65 exact groups replayed locally (10207 + 3369). 124 sources and 698 audits expected.


## Revision 67 — hybrid Python-only gate and lower-valence ten-factor advances

Host R66: full strict PASS, 124 Lean sources, 698 standard-axiom audits, 4 updated / 120 unchanged / 0 absent, 41.28 s Lake build, 157.60 s full arithmetic suite. R66 is the latest kernel-certified revision.

The dashboard requested a genuine root verify_python.py entry point. It calls the same python_preflight used by verify_build.py (manifest hashes, source inventory and forbidden-shortcut scan, static audit schedule and exact-group coverage, exact rational arithmetic suite and existing build-flow checks). Assertions cannot be disabled. Candidate-only results use verification-python-status.json and verification-python-log.txt and never resolve or invoke Lean; they do not change full verification status, proof files, or promote any formal result. The full verifier retains strict build warning/error handling and complete actual axiom audit. No per-certificate cache was implemented; exact groups still rerun in either gate.

TenNearLowerDeficits provides 11 signed exact-degree exceptional row bounds and four sufficient all-row balance theorems for p=7,8,9,10. SexticConjugateTransfer transfers the already certified real conjugate fourth-row scalar bound to the actual polynomial with explicit normalized coefficient/evaluation assumptions and exterior degree/root hypotheses. It does not prove the general complex sextic. All R66 mathematical source bytes preserved except audit imports/list.

Local: 3759 new exact checks (90 weight certificates, 3157 balance identities, 512 normalized coefficient transfers); static coverage 64 exact groups and 714 audit names; simulated candidate routing/failure propagation/full-status isolation; actual fail-closed incomplete-source and disabled-assertion tests; negative coverage tests. Complete checkout and Lean unavailable locally: full Python gate and Lean gate not claimed for R67. Apply over R66. Expected 126 Lean sources and 714 audits.


## Revision 68 — typed sextic rewrite and first-balance reductions

R67 host exact checks and static coverage passed, and TenNearLowerDeficits compiled. SexticConjugateTransfer failed at line 52 due to an ambiguous coefficient rewrite. Replace it with explicitly typed X-shift and constant-multiplication equalities. No change to its statement or to any previously compiled mathematical module.

TenNearBalanceReduction establishes that the first signed deficit balance implies all later balances at p=7,8,9,10 and degree p+10. Componentwise nonnegative differences use multipliers 3,5,3; 3,3; 1; and 2 respectively. Four sufficient all-row bounds and four strict counterexample balance restrictions are added.

Local: R67 3759 exact checks replayed; R68 2765 new exact checks. Full checkout and Lean unavailable locally. Latest full certification R66 (124 sources,698 audits). Expected R68: 127 Lean sources,722 scheduled audits. Python-only entry point unchanged. Apply over R67.


## Revision 69 — warning cleanup, eleven-factor envelope and conjugate factorization

R68 host: arithmetic suite passed; all 127 sources compiled and 722 audits scheduled. Strict gate rejected six linter warnings from three redundant sequence-focus combinators in SexticConjugateTransfer. Replace precisely those three combinators with sequential tactics; no linter suppression, statement changes or dependency changes. Latest strict checkpoint R66.

ElevenNearDegree: derive the tenth rising moment and all eleven paired-block row and weighted sum identities for p>=8. Exact comparison for p=16,17,18 gives degree<=p+11 and a counterexample degree>=p+12 in that range. Finite exploratory comparisons p=19 through 34 are not a proof of a uniform threshold.

SexticConjugateFactorization: derive four low coefficients of normalized quadratic multiplication, the quartic coefficient formulas, and the normalized conjugate fourth-row theorem with the actual factorization instead of separate coefficient/evaluation identities. The exterior-root, normalization, real u and conjugate-parameter assumptions remain.

Local: R68 2765 exact checks replayed; R69 10815 new exact checks. Full historical checkout and Lean unavailable locally. Expected 129 Lean sources, 734 scheduled audits and 66 exact groups. Apply over R68. Python-only entry point preserved.


## Revision 70 — conjugate proof repair and uniform eleven-factor bounds

R69 host: full arithmetic suite passed; ElevenNearDegree and SexticConjugateTransfer compiled successfully, with the previous warnings resolved. SexticConjugateFactorization failed at three constant-polynomial coefficient simplifications and one multiplication-associativity goal. Latest strict checkpoint R66.

Repair the three constant coefficient goals by explicitly changing the polynomial one to C 1 and normalizing coeff_C only. Add mul_assoc to evaluation simplification. No statement or dependency changes.

ElevenNearUniform: reuse the compiled eleven-factor moment/row identities, finite p=16..18 and general second-target valence ratio. At p>=19 and distance R<=19 use a fixed binomial lower bound with top index 39; at R>=20 use choose(2R+1,12) and exact nonnegative shifted polynomial coefficients. Later rows satisfy W_i(R)<=R W_1(R) for R>=20. Thus the new candidate theorem covers degree<=p+11 for all p>=16 and forces counterexample degree>=p+12 in that range.

Local: R69 10815 exact checks replayed; R70 24630 new checks. No local Lean or complete historical source checkout. Expected 130 Lean sources, 742 scheduled audits and 67 exact groups. Apply over R69. Python-only entry point preserved; no cache changes.


## Revision 71 — close constant-coefficient simplifications and localize eleven-factor first deficits

R70 host: all 67 arithmetic groups passed (24630 new checks), but the sextic factorization module left three identical goals `(if False then 1 else 0) = 0`. The evaluation associativity correction succeeded. Full Lake run failed, with 129 unchanged artifacts and one absent. The uniform eleven-factor module is not independently confirmed by the log; latest strict checkpoint R66. Replace the three overly restrictive `norm_num only [coeff_C]` tactics with ordinary `norm_num [coeff_C]` so the standard conditional simplification is available. No statement changes or linter suppression.

ElevenNearFirstDeficits uses the compiled eleven-factor envelope, exact weight domination for all later output rows at p=13,14,15, and primitive signed first-row deficit vectors. The all-row inequalities at exact degrees 24,25,26 follow from their respective single sufficient balances; any violation must be at the first output row with a strictly positive first-row deficit. The positive input deficits are confined to indices 1,2 at p=13 and index 1 at p=14,15. No dependence on the still-unconfirmed uniform proof.

Local: 3462 new exact checks (420 tail comparisons, 42 signed weight identities, 3000 rational jet identities). Host verification pending; expected 131 Lean sources, 757 scheduled audits, 68 exact groups. Python-only entry point unchanged. Apply over R70.


## Revision 72 — direct constant coefficient repair and target-index growth

R71 host: arithmetic PASS (182.30 s), ElevenNearFirstDeficits compiled, SexticConjugateFactorization failed on three positive-index coefficients of the constant polynomial one. The repair uses a direct typed constant-coefficient lemma, with an explicit `coeff_C`/`if_neg` rewrite fallback, avoiding broad simplification. All compiled mathematical sources are preserved.

The new general target-index theorem bounds `(n+p) D(p,k,n) <= (n+1-p) D(p,k,n+1)` for `0<k<=p<n`, via the exact cross-gap `(p-k)(p+k)(2n+1)` and the certified target recurrence. The division form is also supplied. The bound is sharp at `k=p` (checked exactly in Python; no new Lean equality theorem claimed). This is a reusable weight comparison, not a new unrestricted coefficient inequality. R72 exact group passes; Lean verification pending. Last strict checkpoint R66.


## Revision 73 — warning cleanup and iterated target growth

R72 host: all 132 Lean sources compiled, 760 scheduled audit declarations, 7 linter warnings (six unreachable/unused fallback warnings and one unused push_cast). Strict gate rejected warnings; last strict checkpoint R66. Remove only those redundant tactics, retaining the successful direct coefficient lemma. All remaining prior mathematical modules are byte-identical. R72 uniform eleven-factor and normalized conjugate fourth-row theorems compiled.

New candidate results: the recursive product of sharp diagonal ratios is nonnegative and lower-bounds all successive target weight growth, hence also the full weighted Goodman majorant for arbitrary target offsets. Python independently checks the closed binomial quotient, diagonal equality, all input weights and nonnegative weighted sums; the closed binomial quotient and exact equality are not new Lean theorems in this revision. No unrestricted coefficient conjecture is claimed. New Lean proofs await host verification.


## Revision 74 — exact diagonal normalization and signed conjugate centers

R73 host strict PASS: 133 Lean sources, 764 audited declarations, no missing artifacts; 46.57 s build, 191.06 s exact verification. The dashboard establishes R73 as its hybrid batch baseline. R74 preserves every certified mathematical source byte-for-byte. New candidate modules prove exact diagonal growth, cross-multiplied monotonicity of diagonal-normalized weights and the entire majorant, and remove the two nonnegative-center hypotheses from the normalized real conjugate fourth-row theorem using the certified complex phase inequality. The positive real interior zero and explicit normalized quotient factorization/exterior hypotheses remain required. No unrestricted conjecture is claimed. Python-only candidate gate remains unchanged. New proofs await host Lean verification.


## Revision 75 — read-only candidate verification

R74 host Python-only verification passed all 71 arithmetic groups, 770 scheduled declarations and 13 build-flow checks (203.55 s exact suite), but the dashboard rejected tracked-file mutations. The exact changed file was not reported. The project verifier previously wrote candidate reports into the checkout and child imports could write full-build logs and bytecode there. R75 redirects candidate reports to an external temporary directory for the duration of the run, propagates that directory and no-bytecode mode to children, preserves stdout/exit status, and exercises both candidate entry points on a disposable fixture checkout. Full Lean verification continues to write its ordinary reports. No new mathematics, all R74 mathematical sources and arithmetic checks unchanged; R73 remains the certified baseline.


## Revision 76 — lower-valence eleven-factor cutoff and reciprocal ratio

R75 host Python-only candidate 1/8 accepted; all 71 exact groups and 5 read-only regressions passed. R73 remains the strict baseline. New exact-degree cutoff theorem for p>=8 identifies the possible nonzero input coefficients in every exceptional row of the eleven-factor envelope; the uniform theorem supplies p>=16. This is a necessary condition on violations, not proof of their existence. A separate four-variable deficit inequality bounds the product of four squared-norm ratio majorants by 16/81 when their total deficit is at most one half; equality occurs at equal deficits 1/8. This is an algebraic step toward complex boundary-ratio transfer, not a new valence obstruction. No verifier changes. All new Lean proofs await full verification.


## Revision 77 — eleven-factor single balances and complex boundary ratio

R76 host Python candidate 2/8 accepted. R73 remains the strict baseline. At exact degree p+11 and p=8..12, the first signed row balance suffices for all rows by componentwise domination of primitive integer deficit vectors; later rows have zero cutoff. The second independent track derives the squared norm ratio for a reciprocal in the closed unit disk and transfers the four-factor 16/81 bound to the actual normalized quartic evaluations at -e and -e/2 (norm multiplier 4/9). The unit alignment and factorization are explicit hypotheses; no complex valence obstruction is claimed yet. No verifier changes. All new Lean proofs await full verification.


## Revision 78 — exact adjusted growth and centered reciprocal moments

R77 host Python candidate 3/8 accepted. R73 remains the strict checkpoint. Multiplying the weights by the target quadratic denominator yields a common exact multiplicative recurrence for every input k, its iteration, and cross-product separation. Independent complex track: exact pairwise-difference identities for second and third symmetric moments imply errors less than 15/32 and 15/16 from the equal-reciprocal values if the first moment exceeds 7/2 in modulus. The resulting fourth-expression error is less than 15/32 + (15/16)|u|. These are candidate Lean theorems, not an unrestricted sextic result. Both verifier entry points unchanged.


## Revision 79 — exact adjusted majorant, endpoint growth and phase-sensitive moment error

R78 host Python candidate 4/8 accepted. R73 remains the strict checkpoint. The entire adjusted majorant has exact common growth; the unadjusted majorant has sharp endpoint growth factors, attained for jets supported only on k=p or k=1. Independent sextic track: the complementary pair dispersion identity controls each pair partition by the full dispersion. Combining the second and third moment identities before taking norms gives a phase-sensitive error less than (15/64)(1+|1-us|)+(5/16)|u| for |s|>7/2. This does not establish unrestricted sextic valence. Both verifier entry points unchanged. All new Lean declarations await kernel verification.


## Revision 80 — relative input growth and complementary cubic remainder

R79 host Python candidate 5/8 accepted. R73 remains the strict checkpoint. Exact adjusted separation yields relative growth monotonicity for any ordered input indices k<=l, not just the diagonal. Independent sextic track: complementary partition squares exhaust the dispersion, and the centered cubic remainder factors into three complementary pair sums divided by eight. The rational tangent bound gives fourth-expression error at most (15/64)|us-2|+(3/16)|u| when |s|>7/2. The new bound preserves phase and reduces the coefficient of |u| from 5/16 to 3/16. It does not establish unrestricted sextic valence. Both verifier entry points unchanged. All new Lean declarations await kernel verification.


## Revision 81 — adaptive reciprocal dispersion and input ratio ceilings

R80 host Python candidate 6/8 accepted. R73 remains the strict checkpoint. The exact adjusted separation yields a uniform ceiling on relative growth for any ordered input indices k<=l. Independent sextic track: the complementary cubic product is bounded by 3L/8 for the actual square budget L=16-|s|^2<=15/4, giving error at most L|us-2|/16+3L|u|/64. The moderate band 7/2<|s|<=73/20 and |u|<=8/25 satisfies the normalized fourth-row bound; the new transfer forces |s|>73/20 for any fourth-row violation with the explicit normalized quartic coefficient hypotheses. This strengthens the earlier 7/2 restriction but does not settle the unrestricted sextic problem. Both verifier entry points unchanged; new declarations await kernel verification.


## Revision 82 — hybrid batch boundary, full Lean gate required

R81 host accepted candidate 7/8. R73 remains the last strict checkpoint (133 sources, 764 audited declarations). R82 is a cumulative mathematical overlay of the 14 post-R73 candidate modules, with identical bytes preserved, plus the new strong complex boundary ratio and named batch promotion theorems. One explicit first balance suffices for every exact-degree p+11 case at p=8..15; p>=16 is unconditional. A strict counterexample requires both a failed balance and a nonzero exceptional input. The consolidated relative weight sandwich combines the two ordered-index growth inequalities. For aligned complex reciprocal first moment at least 73/20, the quartic half-radius ratio is at most 196/729, and a normalized fourth-row violation forces such an aligned direction. These results remain candidates. Run `python -X utf8 verify_build.py` using the unchanged strict verifier, not merely the Python-only entry point. All prior arithmetic groups and audit declarations remain required. No certification is claimed before successful host kernel verification.


## Revision 83 — repair the batch-boundary Lean failures

R82 host arithmetic and regression checks passed, but full Lean failed with four direct module failures and three blocked modules. Nine new modules compiled; 133 previously compiled modules were unchanged. Replace incorrect multiplication cancellation projections with explicit positive-factor strict-order contradictions (including the blocked input-ceiling module). Establish strict positivity of the sum in both boundary ratio proofs using the assumed strict inequality and nonnegativity, normalize all complex factor norms before applying real product inequalities, and expose the local dispersion budget before scalar transitivity. All theorem statements, mathematical checks, audit coverage and both verification entry points remain unchanged. No new theorem is promoted; R73 remains the strict checkpoint. Run the ordinary full gate using `python -X utf8 verify_build.py`. No clean build is needed.


## Revision 84 — explicit adaptive scalar normalization

R83 host arithmetic and regression tests passed. Four repaired modules compiled; 146 of 149 project modules now have compiled artifacts. The sole direct failure is the final scalar transitivity step of `reciprocal_moderate_fourth_bound`: the two equivalent terms `3*(16-‖s‖^2)/64*‖u‖` and `3*(16-‖s‖^2)*‖u‖/64` are not definitionally equal. Insert a typed intermediate equality proved by `ring` in the existing calculation, rather than rely on definitional reduction. The symbolic equality was independently checked exactly. No theorem statement, audit entry, verifier, or arithmetic test changed. The two blocked modules were reviewed against the compiled prerequisites and are unchanged. R73 remains the strict checkpoint; use the unchanged full gate `python -X utf8 verify_build.py` with incremental Lake artifacts.


## Revision 85 — new hybrid batch after certified R84

R84 host strict PASS: 149 Lean sources, 856 standard-axiom audits, 78 exact groups. All cumulative R74–R82 results audited; batch reset. R85 adds exact cleared-denominator relative weight gap identities and a phase-cone zero-pair boundary ratio. Combined with the R84 strong quartic boundary ratio, the normalized fourth-row violation hypotheses force a full-polynomial radial norm drop at an aligned direction, bounded by 392/405. The new results are candidates only; the norm comparison by itself is not a valence contradiction. The unchanged Python-only entry point and full gate remain in force.


## Revision 86 — absolute boundary and majorant normalization

R85 host Python candidate 1/8 PASS: 151 Lean sources, 863 scheduled audits, 79 exact groups; no new Lean certification. R86 adds the exact quadratic correction to the adjusted majorant and a cleared-denominator uniform normalized error bound. The complex sextic track uses the certified 73/20 concentration threshold to obtain a 49/1600 normalized quartic boundary estimate and the full polynomial bound 49/200 times the first coefficient magnitude. This is a necessary condition for a hypothetical normalized fourth-row violation, not a valence contradiction. Both verification entry points remain unchanged. R84 remains the certified baseline.


## Revision 87 — adaptive third coefficient and normalized growth

R86 host Python candidate 2/8 PASS: 153 Lean sources, 871 scheduled audits, 80 exact groups; no new Lean certification. R87 retains the actual dispersion in the centered second moment and excludes normalized third-row violations if the squared reciprocal first moment is at most 8. The general-order track derives an exact quadratic growth gap and monotonic normalized majorant after removing common adjusted growth. Both verification entry points remain unchanged. R84 remains the certified baseline.


## Revision 88 — refined third-row phase and arbitrary-order moment expansion

R87 host Python candidate 3/8 PASS: 155 Lean sources, 879 scheduled audits, 81 exact groups; no new Lean certification. R88 derives a stricter third-row counterexample radius and phase disk under the normalized quotient coefficient hypotheses. The general-order track constructs the entire even input moment hierarchy, exact common growth, and an arbitrary-order finite expansion of the majorant with an explicit moment remainder. Both verification entry points remain unchanged. R84 remains the certified baseline.


## Revision 89 — coupled third-row restrictions and arbitrary-order moment remainder

R88 host Python candidate 4/8 PASS: 157 Lean sources, 889 scheduled audits, 82 exact groups; no new Lean certification. R89 derives coupled radius, moment and phase restrictions for normalized third-row violations, and proves sharp endpoint remainder bounds at arbitrary expansion order, including a bound in terms of the common-growth adjusted majorant. Both verification entry points remain unchanged. R84 remains the certified baseline.


## Revision 90 — squared third-row phase and adjusted moment log-convexity

R89 host Python candidate 5/8 PASS: 159 Lean sources, 895 scheduled audits, 83 exact groups; no new Lean certification. R90 retains the exact squared complex phase multiplier in the third-row obstruction, and proves the finite weighted variance identity and arbitrary-order adjusted moment log-convexity. Both verification entry points remain unchanged. R84 remains the certified baseline.


## Revision 91 — sharp third-row radius and adaptive moment tails

R90 host Python candidate 6/8 PASS: 161 Lean sources, 901 scheduled audits, 84 exact groups. R91 derives the moment-dependent radius ceiling and the strict squared radius bound 8|u|² < 1 using the reverse triangle inequality and the coupled phase estimate. The arbitrary-order adjusted moment now gives two-sided bounds on the actual finite expansion remainder and its common-growth prediction. Both verification entry points remain unchanged. R84 remains the certified baseline.


## Revision 92 — full-gate batch consolidation

R91 host Python candidate 7/8 PASS: 163 Lean sources, 907 scheduled audits, 85 exact groups. R92 preserves all 14 post-R84 candidate modules, adds named third-row phase/radius and arbitrary-order expansion promotion theorems, strengthens the radius ceiling to 2(S+4)/(S²+8S+8), and derives a variance-sensitive remainder inequality. Both verification entry points remain unchanged. R84 remains the certified baseline until the full host gate succeeds. Run python -X utf8 verify_build.py, not merely the Python-only candidate verifier.


## Revision 93 — repair the actual third Goodman row and strict Lean warnings

R92 full host arithmetic PASS; Lean failed in SexticThirdAdaptive because the formal Goodman row is 5|a1|+4|a2|, not 6|a1|+4|a2|. Nine new modules compiled, five dependents were blocked, and two modules had unnecessary tactic-sequence warnings. R87--R92 third-row claims using six are only auxiliary six-weight comparisons and must NOT be interpreted as actual Goodman restrictions. For example, reciprocal factors (1,1,1,-1/5), u=5/14 give S²=196/25<8 and a strict actual third-row violation (no bivalence claimed). R93 rederives affected candidate statements with the actual row: S²>6, 6r²<1, T<1-2r, 2(4-S)T<r(S²-6), ((24+S²)r+32T)²<S²(40+24T²-15r²S²), and r(24+32S+4S²)<32+8S. Adds named formal weight audit and exact tests computing weights and polynomial coefficients independently. Corrected the two observed linter warnings and analogous downstream syntax. General-order moment and fourth-row mathematical statements are unchanged. Both verifier entry points and all historical arithmetic checks remain intact. Historical six-weight tests are not evidence for the actual third row; the new R93 group checks that row. R84 is still the last strictly certified baseline. Full host verification required, not a new Python-only batch.


## Revision 94 — final strict linter repair

R93 host: all 87 exact groups passed, including 72,493 corrected actual-row checks. Lake built successfully (18,619 jobs, 164/164 project sources, 10 updated, 154 unchanged, zero absent). The printed audit contains all 913 expected declarations with only allowed standard axioms, independently checked against the existing audit validator. The strict gate failed solely because `reciprocal_third_tradeoff_scalar` declared unused nonnegativity arguments `hr` and `ht`. Rename those binders `_hr` and `_ht` as recommended by Lean's linter; retain their types and every mathematical conclusion and proof body. Calls are positional. No linter is disabled. No new mathematical result is introduced. R84 remains the last strict certified checkpoint until the unchanged full host gate passes. The 57 post-R84 declarations have compiled and appeared in the R93 audit, but are not yet promoted by the project gate. R94 changes one Lean source only; all exact test groups, audit entries and verification scripts remain identical. Preserve incremental build artifacts.


## Revision 95 — ordered coefficient blocks and actual reciprocal energy

R94 host strict gate PASS: 164 sources, 913 standard-axiom audits, 87 arithmetic groups, zero errors/warnings. Hybrid batch reset. R95 lifts certified pairwise target-weight order and ceiling to finite ordered input blocks and derives the actual reciprocal energy threshold E+|s|^2>10 for a strict third-row violation using the actual five-weight row. Both verifier entry points unchanged. New candidates await full Lean certification.


## Revision 96 — actual energy tradeoffs and coefficient-block shares

R95 host Python candidate 1/8 PASS: 166 sources, 921 scheduled audits, 88 arithmetic groups, 39,979 new checks. R94 remains certified (164 sources, 913 audits). R96 retains actual reciprocal energy in the coupled third-row phase/radius inequalities using the correct five-weight row. It also lifts ordered block comparisons to denominator-free share order and adjusted-share ceilings. Verifiers unchanged; no Lean promotion.


## Revision 97 — squared energy phase and moment odds variance

R96 host Python candidate 2/8 PASS: 168 sources, 927 scheduled audits, 89 arithmetic groups, 27,864 new checks. R94 remains certified (164 sources, 913 audits). R97 retains actual reciprocal energy in the coupled third-row phase/radius inequalities using the correct five-weight row. It also lifts ordered block comparisons to denominator-free share order and adjusted-share ceilings. Verifiers unchanged; no Lean promotion.


## Revision 98 — energy radius and sharp endpoint variance

R97 host Python candidate 3/8 PASS: 170 sources, 932 scheduled audits, 90 arithmetic groups, 24,337 new checks. R94 remains certified (164 sources, 913 audits). R98 eliminates the phase residual from the energy-sensitive squared inequality using the correct Goodman row. It also bounds the unadjusted moment variance and adjusted mean gap by a sharp endpoint secant bound. Verifiers unchanged; no Lean promotion.


## Revision 99 — energy phase projection and target moment ordering

R98 host Python candidate 4/8 PASS: 172 sources, 938 scheduled audits, 91 arithmetic groups, 30,101 new checks. R94 remains certified (164 sources, 913 audits). R99 derives an energy-sensitive phase disk and real projection inequality using the correct Goodman row. It also establishes target-to-target monotonicity of the normalized even moment ratios via a symmetric cross-weight identity. Verifiers unchanged; no Lean promotion.


## Revision 100 — coherent reciprocal dispersion and exact bridge variance

R99 host Python candidate 5/8 PASS: 174 sources, 944 scheduled audits, 92 arithmetic groups, 22,515 new checks. R94 remains certified (164 sources, 913 audits). R100 retains cancellation in the exact complex centered second moment, sharpening the energy threshold and squared phase restriction. It also gives an exact common-bridge variance formula for the target-to-target moment mean gap, including zero mass. Verifiers unchanged; no Lean promotion.


## Revision 101 — coherent radius and sharp transport variance bound

R100 host Python candidate 6/8 PASS: 176 sources, 953 scheduled audits, 93 arithmetic groups, 34,069 new checks. R94 remains certified (164 sources, 913 audits). R101 eliminates phase residual with coherent energy and proves the sharp endpoint bridge variance upper bound, including transport gap and zero mass. Verifiers unchanged; no Lean promotion.


## Revision 102 — full-gate batch consolidation

R101 host Python candidate 7/8 PASS: 178 Lean sources, 956 scheduled audits, 94 exact groups. R102 preserves all 14 post-R94 candidate modules, retains coherent energy in coupled phase tradeoffs and phase projection, and derives a uniform bridge variance cap and named transport certificate. Both verification entry points remain unchanged. R94 remains the certified baseline until the full host gate succeeds. Run python -X utf8 verify_build.py, not merely the Python-only candidate verifier.


## Revision 103 — strict bridge proof repair

R102 host: all 95 arithmetic groups passed (336.37 s in full gate); 176 of 179 sources compiled, 12 updated and 164 unchanged, 3 absent. Four warnings and one direct proof error prevented strict promotion. In `target_bridge_moment_transport`, derive the exact later weight by `eq_div_iff` using the established positive denominator, substitute it and normalize by `ring`. This replaces the erroneous multiplier after `field_simp`; no mathematical statement or hypothesis is modified. Remove the redundant `<;> ring` after the already closing `field_simp` in `target_bridge_moment_step`, and remove the unused reverse `Finset.mul_sum` simp argument in `finite_cross_mean_identity`. No linter is disabled. The two blocked modules `TargetMomentBridgeUpper` and `Batch102Promotion` remain unchanged after source review. All 962 audit entries and 95 exact groups are preserved, as are both verifier entry points. R94 remains the strict certified checkpoint; run the full `python -X utf8 verify_build.py` gate again with existing incremental build artifacts.
