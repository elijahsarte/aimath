# Goldman

## Prior session — informal, unchecked

Conditional on surface bracket interpretation. For primitive words of lengths m <= n, try n > m + 2R(Y) with R longest repeat. Align equal cyclic products by their shorter shift and use uniqueness of the remaining long factor. Check actual problem statement first.

## Correction and recovery

The surface-bracket idea is unrelated. The source Goodman/Core.lean asks for A. W. Goodman's coefficient inequality. For a series f(z) = Σ b_k z^k with b₀ = 0 representing an analytic function on the whole open unit disk having at most p distinct preimages of each value, prove

    |b_n| ≤ Σ_{k=1}^p D(p,k,n) |b_k|,  1 ≤ p < n,
    D(p,k,n) = 2k(n+p)! / [(p+k)!(p-k)!(n-p-1)!(n²-k²)].

The repository verification-status.json reports R103 Lean PASS, conjecture open. The R103 research note predates that gate. Existing results include the exact bridge variance identity and endpoint upper bound for the unnormalized moment difference, plus conditional restrictions on sextic third-coefficient violations. These do not supply an unrestricted analytic transfer from finite valence.

## Sharp normalized transport at fixed earlier mean

Informal proof. Fix p ≥ 2, m > n > p, integer r ≥ 0. Take the probability law P on x = k² proportional to x^r D(p,k,n)|b_k|. Exclude zero total mass, for which all unnormalized moments vanish. Let u be its mean and z the analogous mean at m. By the factorial formula, the later law is P reweighted by R(x) = (n²-x)/(m²-x) and renormalized.

For square nodes a < c bracketing u put

    G(a,c) = (u-a)(c-u)(R(a)-R(c)) / ((c-u)R(a)+(u-a)R(c)).

For consecutive squares a,c bracketing u we have

    G(a,c) ≤ u-z ≤ G(1,p²).

Indeed let v = u-G(a,c), the later mean of the two-point law on a,c with initial mean u. The chord L of h(x) = (x-v)R(x) through a,c satisfies L(u) = 0. Direct subtraction gives

    h(x)-L(x) = -(m²-n²)(m²-v)(x-a)(x-c) / [(m²-x)(m²-a)(m²-c)].

All nodes are outside the open interval for consecutive squares, hence E h ≤ 0. For the endpoint chord all nodes are inside the closed interval, hence E h ≥ 0. In either case E h = (z-v) E R. Equality requires all mass on the two chord nodes, which also suffices. This establishes sharpness for arbitrary coefficient magnitudes. Realizability of such extremal data by an analytic extremizer is a separate issue.

Exact Python evidence from `python3 -X utf8 research-campaign/goldman/transport.py` passed all 8,672 inputs for p from 2 through 6, nonzero magnitude vectors over {0,1,2}, n in {p+1,2p}, m-n in {1,5}, r in {0,2}. No new Lean verification. Publication pending on research/five-codex from remote main b865c15 and local recovery eb0b3b1.

Next derive the optimal mean-free cap and test whether observed means at two indices force stronger constraints at a third. Coefficient magnitudes alone lose the cancellations needed to connect the majorants back to valence.

### Mean-free cap and a third target

Optimizing the upper chord gives a sharp uniform cap on u-z. Write M = R(1), N = R(p²), d = p²-1. At the endpoint law with upper mass t the gap is d(M-N)t(1-t)/((1-t)M+tN). The denominator exceeds t(1-t)(√M+√N)² by ((1-t)√M-t√N)². Thus the sharp cap is d(√M-√N)/(√M+√N), attained for t = √M/(√M+√N).

Now fix p ≥ 3 and three increasing target indices with squares A < B < C. Let u,z,w be the corresponding means. The first two give sharp bounds on w by the following informal argument. Keep the earlier law P. Expanding E_P[(x-z)(A-x)/(B-x)] = 0 gives

    e = E_P[1/(B-x)] = (u-z+B-A)/((B-A)(B-z)).

Define Q by dQ = dP/(e(B-x)). Its first and second moments are h = B-1/e, j = B²-(B+u)/e. Conversely every Q matching h,j recovers a law P by this formula with the prescribed u,z.

Choose l the least node. If h=l the law is forced. Otherwise s = (j-lh)/(h-l) is the mean on remaining nodes after weighting by x-l. Choose consecutive remaining nodes a,b bracketing s. There is a matching distribution q on l,a,b with weights

    q_x = (j-(y+z')h+yz') / ((x-y)(x-z')),   {x,y,z'} = {l,a,b}.

Quadratic interpolation proves moment matching. The weight at l is nonnegative since (x-a)(x-b) is nonnegative on the grid. The other two signs follow by bracketing s. The same construction works with l the greatest node, using weight l-x.

Let v be the third mean recovered from q and put H(x) = (x-v)(A-x)(B-x)/(C-x). The quadratic interpolant L at l,a,b obeys

    H(x)-L(x) = (C-v)(A-C)(B-C)(x-l)(x-a)(x-b)
                 / [(C-x)(C-l)(C-a)(C-b)].

The remainder is nonnegative for least l and nonpositive for greatest l. Since E_Q L = E_q H = 0, and E_Q H has the sign of w-v, these give the sharp lower and upper bound respectively. Equality requires support inside the matching triple. Sharpness again refers to the abstract law.

Standalone `python3 -X utf8 research-campaign/goldman/triple.py` passed all 19,644 exact cases, all nonzero earlier mass vectors in {0,1,2}^p for p=3 through 8, indices (p+1,p+2,p+3) and (p+2,2p,4p), both equality tests included. This is Python evidence accompanying the informal proof. Lean promotion and remote publication remain pending.

## Complex reciprocal strip, 15 December

Read the original Goodman.Core problem and the read-only sibling checkout's eb0b3b1. Its provisional bracket interpretation is superseded. R103 remains the last reported project-wide Lean gate. Reproduced the exact transport and triple counts above and all 177 signed-grid exclusions in line.py. The recovered informal argument in line.md covers signed collinear reciprocals for third and fourth rows of the bivalent zero-pair sextic. The new strip.md removes collinearity whenever every reciprocal has imaginary part of absolute value at most 2/25 in the frame of their sum. It also bounds the real squared energy required by any third-row violation, without assuming a strip.

Exact arithmetic in python3 -X utf8 research-campaign/goldman/strip.py verified every rational comparison and the whole interval via 20,000 subintervals. The analytic arguments are informal. There is no new Lean certification. The negative reciprocal needs a separate denominator estimate as documented in line.md. The remaining obstacle is wide angular dispersion. Next exploit stationary minima and the common angle in the four denominators rather than treating them independently. Local campaign branch research/five-codex, publication pending confirmation from the coordinator.

## Bivalent sextics, arbitrary phases

The earlier strip restriction is removed in sextic.md. A centered cubic
identity on four reciprocal roots controls the combination SE−F. The
opposite fiber then gives the third bound directly. In the zero fiber
a fourth violation forces |a₃|/|a₁| > 142/25, permitting an opposite
fiber small enough to rule out that violation too. In combination with
the repository's bivalent_sextic_counterexample_region this is an
informal proof for all rows at degree six and p=2. No new Lean claim.
The unrestricted problem remains open. The exact Python script cubic.py
checked the rational endpoints and 35,960 Gaussian grid multisets.
A next step is promotion of the centered complex estimate and
opposite-pair argument into Lean. Extending past degree six requires
sharper bounds on higher odd terms or a replacement for the quadratic
root estimate.

Earlier complex strip checkpoint confirmed on research/five-codex
at c8eda533e9d0c0989c713a5f5e32181af351f5de. The new cubic proof is
ready for publication by the coordinator.

## Uniform margins in both low rows

A new informal argument in margins.md gives 4.96 and 3.96 as third-row
weights and 15.8 and 9.6 as fourth-row weights for every at-most-bivalent
polynomial of degree at most six. It uses an AM–GM bound on the opposite
fiber boundary, including the case of a double root at zero. Arithmetic
checks in margins.py passed with exact fractions. The fourth corner
minimum is 1/40. Sharp constants, the degree-seven case and the full
analytic conjecture remain open. No new Lean certification.

## Bivalent degree seven

The argument in seventh.md covers all rows from the fifth on at degree
seven and valence two. It uses Vieta's second moment to force an opposite
pair, then a centered energy bound on the exterior quintic. Exact rational
checks in seventh.py passed with small-sum fifth-row margin 11/30. This
is an informal polynomial argument. For the fourth row, the direct
quintic analogue of the earlier cubic cancellation is too weak near
five aligned reciprocal factors. Additional restrictions from a second
fiber or a modulus estimate seem necessary.

## Signed area closes both low rows in degree seven

The argument in area.md gives an informal proof of rows three and four for
all bivalent polynomials of degree at most seven. Combined with seventh.md
it gives every required row for degree seven. The new ingredient is a
signed-area bound for the outer inverse square root in a saturated zero
fiber, with Schur complement estimates yielding a disk for its second
coefficient. The bound itself extends to higher degrees. Exact Python
replay in area.py covers 627 third-row and 36 fourth-row boxes. No new
Lean claim. The next question is how far the area bounds extend with six
or more exterior factors. Without a nearby second preimage this argument
does not provide a global analytic coefficient theorem. Publication of
the signed-area work is pending on research/five-codex.

## Degree eight by a centered fourth-power cancellation

The same signed-area disk, with a larger admissible second-zero radius,
covers all bivalent polynomials of degree at most eight. The fifth row
uses cancellation of M₃ in 8(SF−G) and a centered estimate on M₂. See
eighth.md and eighth.py for the informal argument and the 2,115-leaf
rational certificate. No Lean claim. Higher degrees reduce the force of
the projected second-coefficient inequality, so the next candidate is to
retain a third coefficient in the signed area test. Publication pending.

GitHub research/five-codex last observed at 181db46. New local work is pending publication after HTTP 403.

## Joint signed-area disk at degree nine

A new joint ellipsoid for h₂,h₃ gives the fourth row at degree nine,
where the single projection failed. Both third and fourth rows now have
informal proofs in ninth.md and an exact 5,314-leaf replay in ninth.py.
Higher rows for that degree are still under investigation. No Lean
verification. Publication of this step is pending.

## Degree nine completed informally

The remaining rows now follow from a quadratic modulus estimate on
centered moments, a weighted Fourier bound, and a joint projection
of M₂ and M₃ using the nonnegative slack in the second projection.
See upper_ninth.md and upper_ninth.py. All 272 upper-row rational leaves
passed. Together with ninth.md this gives an informal proof for
all bivalent polynomials of degree at most nine. Higher degrees and
the unrestricted analytic theorem remain open. No new Lean check.
Publication pending.

## Arbitrary analytic valence with an initial gap

The signed-area argument in gap.md no longer assumes a polynomial or
valence two. For order p at zero and a next possible coefficient at
p+d it gives the sharp ratio 2p/d, classifies equality, gives a stability
estimate for the outer power and proves the Goodman rows up to p+3d−1
when d≥2. The analytic proof is informal. Exact regression checks in
gap.py cover 144 pairs p,d. Extensions to later rows and to nonsaturated
initial data remain open. No Lean claim. Publication pending.

## Long analytic ranges

For a saturated zero and vanishing coefficient at p+1, cones.md proves
strict rows through offset 56 at p=2, through 100p at p≥3 and through
10000p at p≥100 with intermediate ranges. The analytic proof uses the
signed-area norm at 21 choices of radius and weight, then log-concavity
and a binomial convolution to lift finite inequalities. The exact checker
cones.py passed 572 lifted endpoints plus eight fixed-valence endpoints.
The remaining unbounded tail and nonsaturated coefficients are open.
No new Lean claim. Publication pending on research/five-codex.

## Unbounded analytic tail for p≥3

The logarithmic area argument in tail.md closes all remaining offsets
in the saturated initial-gap subclass when p≥3. An average over radii
controls growth, and a second area inequality for |f'|²/|f| recovers
the missing power in the coefficient estimate. Combined with cones.md,
this is an informal proof for every analytic row when ord₀ f=p≥3 and
bₚ₊₁=0. The integral upper bound 1.43 and final scalar comparisons were
checked by exact arithmetic in tail.py. No Lean certification. The
p=2 tail and removal of both initial hypotheses remain open. Publication
pending on research/five-codex.

## The saturated gap-two analytic result now includes p=2

Optimizing the multiplier on the logarithmic energy slack yields the
finite-radius estimates needed for valence two. The exact replay in
double_tail.py passes 308 radial cells and both terminal comparisons.
See double_tail.md. Together with cones.md and tail.md this is an
informal proof for every analytic row for every p≥2 when ord₀ f=p
and bₚ₊₁=0. The general case is still open. No new Lean claim.
Publication pending.

## Small nonzero first coefficient

See near_gap.md. For every p≥2 with a saturated zero, the informal
analytic argument now proves all rows strictly when |bₚ₊₁|≤p|bₚ|/100.
This removes exact vanishing on an explicit neighborhood. The p=3
tail comparison failed with the previous starting radius and rounded
constant. Starting at 17/18 repaired it. Python exact checks passed
for 30 endpoint comparisons, 308 radial intervals and all terminal
constants (near_gap.py), plus a rerun of double_tail.py. No new
Lean verification. The larger logarithmic coefficient regime and
orders below p remain open. Next try tracking the first term's
negative quadratic contribution and its phase in the energy slack.
Remote research/five-codex was confirmed at 52db0dd before this
checkpoint. The new work awaits coordinated publication.

Publication confirmed on GitHub research/five-codex at f202430, including Goodman 08e24f2 and Bloch f202430.

## Two-thirds logarithmic averaging

The prior near-gap theorem was published at 08e24f2. Averaging the
logarithmic energy on the shorter radius-exponent interval [0,2/3]
improves the informal all-row result to |bₚ₊₁|≤3p|bₚ|/100 for p≥2,
ord₀ f=p. See two_thirds.md. Python exact checks in two_thirds.py
passed 24 endpoints, 567 radial cells, the monotonicity and integral
bounds, and the terminal scalar tests. The coarser 1.390 integral
bound fails the last bivalent growth comparison. No Lean verification
of this argument. The main remaining obstacles are large first
coefficients and smaller vanishing order. A next step is to retain the
weighted circle information instead of estimating individual
coefficients with a single radius. New work awaits central publication.

## A tenth for valence at least three

Recovering the two_thirds result, tenth.md extends the all-row
saturated theorem to |bₚ₊₁|≤p|bₚ|/10 for p≥3. Retaining the negative
quadratic first term and integrating the square-root radial factor
before rounding both matter. Dropping the quadratic term misses the
.661 terminal bound. Exact Python checks in tenth.py passed the
prior derivative, integral, 567 radial intervals, 18 new endpoints
and both tail ranges. Informal analytic proof only. For p=2 the
prior .03 threshold remains. Next investigate replacing the circle
bound by simultaneous radial estimates, or sharpening the energy
kernel. Smaller vanishing orders remain open. Publication pending
central coordination.

## Dyadic energy

The exact moment identity in dyadic.md gives a necessary condition
for infinitely many violations involving the entire logarithmic
sequence at one common angle. It also extends the bivalent all-row
result to |b₃|≤|b₂|/15. Exact dyadic.py checks passed 6 endpoints,
567 radial cells, both growth constants and both tail comparisons.
Analytic argument informal. The loss is small near Koebe rotations,
where it cannot yet rule out violations. Try retaining the angular
dependence inside the coefficient integral. Publication pending
central coordination.

## Eventual strictness for every fixed saturated function

The dyadic direction reduction and the source cut in eventual.md
give an informal analytic proof that the normalized Goodman limsup
is strictly below one for every fixed saturated function outside
the Koebe rotation family. When the limsup is nonzero it is at
most exp(−pE/2) with E the Dirichlet energy of the logarithmic
deviation. No numerical or Lean verification of this new argument.
The cutoff may depend on f. A uniform version needs control of
concentration in the energy tails. Finite rows and smaller vanishing
orders remain open. Publication pending central coordination.

## Shifted logarithms for arbitrary vanishing order

The informal proof in shifted.md gives an explicit normalized
coefficient limsup bound by extracting the Blaschke product over
a value of maximum multiplicity. This proves eventual strictness
when actual valence is smaller than p. For exact valence p with
lower vanishing order it remains to compare the shifted bound
with the first p coefficients. One route is to optimize over w
or exploit cancellation between the zero terms and the energy.
No Lean or computational verification. Publication pending central
coordination.

## Lower vanishing order with annular roots

Using the shifted energy bound, annulus.md obtains eventual strict
Goodman for order p−d with d further zeros of modulus .30 to .85
and p≥floor(3d/2)+3. Only b_{p−d} is needed asymptotically.
Exact annulus.py checks passed 98 finite comparisons and the
uniform induction. Informal analysis only. The root test loses
information for closely spaced or near-boundary roots and cannot
handle missing roots. Keep the first logarithmic coefficient in
the square completion to use b_{p−d+1}. Publication pending central
coordination.

## One further root for all p≥2

Keeping the first square in the shifted estimate proves eventual
strictness at order p−1 if another zero lies between .57/p and
.92 in modulus. See one_root.md. Exact one_root.py checks passed
both convex endpoint comparisons. The argument includes the
bivalent case and remains informal. Roots near zero or near the
unit circle require a different estimate. Publication pending
central coordination.

## Short-offset correction

Review identified an extra factor 2ʲ in the near_gap.md short-row
calculation inherited in two_thirds.md, tenth.md and dyadic.md.
Use short_fix.md in its place. Taking r=j/(2p) and treating j=2
separately recovers all stated ranges, with δ up to .10. Exact
short_fix.py passed all three scalar comparisons. Informal proof.

## Every bivalent row after moving the zero

The Poisson comparison in displaced.md handles all Goodman rows
for normalized F with |c₃|≤1/50 moved by a disk automorphism
with |φ(0)|≤1/125 and recentered in the target. Nonzero displacement
gives vanishing order one. Exact displaced.py checks passed the
first two coefficients, offsets 1 through 30, two tails and 567
radial cells. Informal analytic proof. Next try a p-dependent
displacement for arbitrary p or remove the ramification hypothesis.
Publication pending central coordination.

## Uniform displacement for p≥3

The all-row moving-zero argument extends to every p≥3, with
|φ(0)|≤1/(20000p²) and |cₚ₊₁|≤p/10. See displacement_all.md.
Exact displacement_all.py checks passed low coefficients, 18
endpoints, two uniform tail ranges, derivative, integral and 567
radial cells. Informal analytic proof. The displacement forces
a nearby fully ramified point. A next question is to replace it
by a cluster of p distinct zeros without a critical point of
multiplicity p−1. Publication pending central coordination.

## All rows for arbitrary clustered roots

The full ramification assumption is removed in cluster.md. It proves
informally all rows when p preimages of any one value (multiplicities
allowed) lie in |z|≤10⁻⁶/p² and the residual logarithmic derivative
obeys the specified bound. The key is the additive error 14s in
the half-energy estimate. Exact cluster.py passed the scalar error
bounds, short rows, endpoint and tail comparisons, prior derivative,
integral and 567 radial cells. No Lean verification. Larger clusters
and arbitrary residual logarithmic derivative remain open. A next
step is to replace the worst radius by power sums of the roots.
Publication pending central coordination.

## Cancellation among arbitrary preimages

balanced_roots.md replaces the small cluster by a finite weighted
elementary-symmetric test. For a regular polygon of p≥110
preimages it permits radius 1/4 and small perturbations, under
the previous logarithmic derivative hypothesis. Exact
balanced_roots.py checks passed the margins and uniform induction.
The analytic argument is informal. Retaining power sum phases
or choosing a different comparison circle may enlarge the test.
Publication pending central coordination.

## Coefficient kernel with two independently chosen radii

A review of cluster.md and balanced_roots.md found no further
correction. The new identity in kernel.md uses all first p
coefficients by factoring out the zero polynomial at w=f(0).
Taking complementary sums permits independent radii for A and
its inverse. The result is all rows for p≥20 with p preimages
of f(0) of modulus ≤.01 and |L'(0)|≤.1. Exact kernel.py checks
passed 160 positive endpoints, inverse comparisons and induction,
tail checks, derivative, integral and 567 radial cells. Informal
analytic proof. For larger root radii the accumulated error in
the long-offset estimate is restrictive. A next step is to
derive the flux identity directly for A and its inverse. Awaiting
central publication.

## Exact cancellation for the zero polynomial

Direct expansion with b=log|P| cancels the mixed flux exactly.
polynomial_flux.md uses this to obtain all rows for p≥100, with
p zeros over f(0) of modulus ≤.10 and |T'(0)|≤.10 for the
polynomial residual logarithm. Distinguish T from the Blaschke
logarithm L. Exact polynomial_flux.py passed small estimates,
1,000 endpoints, inverse and tail checks, derivative, integral
and 567 radial cells. Informal proof. Use the precise moment
error instead of a maximal radius to treat less concentrated
root sets. Publication pending central coordination.

## Outliers and distributed roots

The shifted starting circle and power sum conditions of
root_spectrum.md prove all rows under |T'(0)|≤.10 and p≥100
for several additional configurations. They include a simple
zero with the other p−1 roots close to a regular polygon of
radius .93. Exact root_spectrum.py passed the new endpoint and
root tests plus the prior 1,000 kernel and 567 radial comparisons.
Informal analytic proof. The method still needs p roots above
the value f(0). Publication pending central coordination.

## Any target value with a controlled root product

The kernel and flux theorem now allows an arbitrary w. The
monic leading coefficient of P absorbs the missing constant
term when the geometric mean root radius is ≤.30. See
free_level.md. In particular the .10 fixed-radius theorem for
p≥100 no longer requires p preimages of f(0). Exact free_level.py
passed the missing-constant and reserve checks plus the earlier
root, 1,000 endpoint and 567 radial comparisons. Informal
analytic proof. Finding such a value remains a restriction.
Publication pending central coordination.

## A divided-difference recurrence beyond small first derivatives

The Euler derivative identity of euler_kernel.md proves all rows
for P exp(pT) with |T₁|≤1.30 and n|Tₙ|≤.06 for n≥2, without
any root radius or valence assumption. Exact euler_kernel.py
passed the endpoint and induction constants and 3,276 separate
row checks. Informal proof. The higher coefficient condition
is not known from valence. A next question is to exploit the
opposite signs in the kernel recurrence for correlated λₙ.
Publication pending central coordination.

## Formal Euler recurrence step

The coordinator verified EulerKernel.lean with the pinned Lean
toolchain and warnings fatal. All three axiom prints list only
propext, Classical.choice and Quot.sound. The formal result
propagates the cleared real recurrence comparison from the prior
row to the next. Construction of the generating functions, the
initial range and the transfer to analytic coefficients remain
informal. Euler kernel notes and Python work reached checkpoint
fe70cfc. Lean publication pending central coordination.

## Reciprocal rational family and equality classification

The reflected kernel of reciprocal.md proves all rows without
a derivative constraint for rational functions R(z/(1+τz²))
of outer degree ≤p, |τ|≤1, analytic on the disk. A sharp row
forces a common unit pole parameter and the prescribed phases
for equality in every row. Koebe polynomial examples obstruct
the small-derivative approach at every level with p preimages.
Exact reciprocal.py checked 18,720 entries and 2,880 zero
boundaries. Informal analytic and algebraic proof. Next try
to replace exact reciprocity by a positive mixture preserving
the lower coefficient phases. Publication pending coordination.

## Cross-valence lifting without common products

lifting.md reduces the coefficient inequalities by one parameter
whenever (1−uz)(1−vz)(f−f(0))/z satisfies the lower rows.
Pairs can vary independently at each step. Exact lifting.py
checked 65,520 cross-valence multiplier identities and 10,500
varying-product basis entries. Informal proof. The principal
new question is whether a pair always exists that reduces
valence or at least yields the needed lower inequalities.
Publication pending central coordination.

## Universal coefficient descent ruled out

descent_obstruction.md constructs, at every p≥2, a p-valent
φᵖ for which no single pair in lifting.md gives a function
satisfying all lower rows. A double pole forces the pair and
a slit-map phase construction then violates the first lower
row. This disproves a proof strategy, not Goodman. Exact
descent_obstruction.py passed the bivalent identities and 52
phase sum checks. The analytic proof is informal. Compactness also gives a
finite obstructing truncation for each example. Investigate
decompositions with separate pairs for different terms. Publication pending coordination.

## Quantitative finite descent obstruction

finite_descent.md uses a different explicit bivalent example
to exclude every common descending pair by row 160000. Exact
finite_descent.py passed the angular-derivative, first-coefficient
and separated radial estimates. This is an informal obstruction
to a proof method, not a failure of Goodman. Publication pending
central coordination.

## General analytic lifting

GitHub 442260c includes the finite descent obstruction. The new
reciprocal_budget.md gives a sufficient lifting criterion for any
analytic factor φ=z h with |hⱼ|≤j+1 and Σ i|[zⁱ](1/h)|≤4.
The proof uses a split convolution budget, with no rationality
assumption. Exact python3 -B research-campaign/goldman/reciprocal_budget.py
passed 145200 comparisons and 900 nonrational entries. Informal proof,
no Lean assertion. Next remove tail restrictions for small p by
using the area theorem instead of the absolute sum. Publication pending.

## Sharpness of the analytic lifting budget

lift_limits.md proves informally that the uniform constant four
in the preceding sufficient condition is best possible, even for
univalent factors near Koebe and even at the first row, for all
p≥3. The lower polynomial satisfies all coefficient inequalities.
This does not contradict Goodman because valence is not asserted.
Exact lift_limits.py passed 894 obstructions. Next study p=2 or
use additional lower information beyond row magnitudes.
Publication pending coordination.

## Typical real lifting

typical_lift.md proves all rows for parameter two with any typical
real factor, and parameter three when its representing variance is
at most two. This includes degree-three complex polynomials of any
normalized real-coefficient univalent φ. Exact typical_lift.py passed
300 budgets and 5340 discrete moment cases. Informal proof. Next
seek a structural replacement for the reciprocal derivative budget
at higher p. Publication pending coordination.

## First-row reduction for typical factors

typical_columns.md proves all rows at p=4 for complex polynomials
of a normalized real-coefficient univalent φ. In every parameter p
it covers P(φ) vanishing after constant removal to order at least
p−max(floor(11p/20),floor(p/2)+1). A first-row test pays the
reciprocal tail using a Schur complement or area. Exact Python
passed 6774 finite tests and 4356 offset checks. Informal proof,
no Lean claim. First failed test at p=5,k=4. Publication pending.

## Sharp real lift classification

typical_sharp.md proves the preceding first-row test is necessary
as well as sufficient for transfer on each column of the lower
coefficient cone. A symmetric slit perturbation attains the test
to first order. The maximal unrestricted real-factor parameter is
four. The proportion of passing columns tends to an algebraic
constant strictly between .556 and .557. Exact typical_sharp.py
passed 1344 positive tests and supplied rational positive slopes
for all 1002 failures through p=70. Informal proof only. This is
a limit of the transfer, not of Goodman. Publication pending.

## Quintic polynomial family

quintic_lift.md uses the forced inverse coefficient at the first
offset to recover the failed transfer column for actual degree-five
complex polynomials of a real-coefficient univalent φ. All rows
follow. Exact Python passed 150 offsets and 1350 inverse examples.
This informal proof covers a subclass of the full
five-valent class. Next target is degree six, where the absolute
tail estimate also fails at infinity. Publication pending.

## Sextic polynomial family

sextic_lift.md couples two steps of the inverse expansion through
ψ²−ψ. The signed moment polynomial now fits all charges, giving
every row for arbitrary complex polynomials of degree at most six
in any real-coefficient normalized univalent function. Exact
sextic_lift.py passed 768 Bernstein coefficients (maximum −4/21),
area constants and 100 coupled rows. Informal proof. Next explore
higher coupled powers and any structural recurrence in the degree.
Publication pending.

## Coupled norm via the exterior Grunsky operator

coupled_norm.md gives a sharp squared-norm inequality for the entire
coupled remainder, with no reality assumption. The proof compresses
tensor powers of the Grunsky contraction. A finite inverse-vector
norm test at parameter 2m suffices for the first column under
the lower m-row bounds, needing only order 1/m² relative norm
deficit. Exact coupled_norm.py passed 1500 charge and 960 formal
transform comparisons. Informal only. The test still leaves a
near-Koebe region. Publication pending coordination.

## Quantitative inverse deficit

inverse_deficit.md forces 2−|φ₂| of a failed even coupled split
to be O(m^{−5/2}), with limsup constant (3/2)√(2π). This assumes
the lower m-row inequalities and concerns the normalized first
input column only. The method combines Loewner inverse bounds,
Bonferroni and central Dyck heights. Exact inverse_deficit.py
passed 185 height checks and 49 direct inverse tests. Informal
proof. Near-Koebe behavior and lower input remain obstacles.
Publication pending.

## All complex univalent polynomial lifts through the second excess row

singleton_paths.md proves the sharp n=p+2 row for every polynomial
of degree ≤p in an arbitrary normalized univalent map. This informal
result needs no lower-valence hypothesis. The inverse Loewner expansion
has independent internal cuts. Inserting a singleton absorbs all but
a small negative part, controlled by the first moment of the driver.
Exact singleton_paths.py passed both finite ranges and 8,184 direct
path checks. Neither general p-valent functions nor higher rows follow
yet. Next investigate signed path expansions at n=p+3 and beyond.
Publication pending coordination.

## Third excess row at large valence

The second-row milestone was confirmed remote at c6d1cd0.
pair_paths.md now treats n=p+3 for every complex univalent polynomial
lift at p≥79. Pair insertion pays for the two negative terms on paths
with enough singletons. A separate test uses the all-singleton term
for small degree gaps. Exact pair_paths.py passed the finite ranges,
tail constants and 3,060 independent marked path checks. Informal
proof only. The coarse density estimates still lose low-valence
cases. Next seek uniform asymptotic coverage for each fixed row.
Third-row publication pending coordination.

## Growing excess rows for all normalized univalent lifts

OpenAI Codex reconstructed the arbitrary suffix expansion and added
the shared-uniform coupling in growing_rows.md. At n=p+h+1 the
Goodman inequality for P(φ) holds informally for p≥2²⁴ h⁴. Individual
columns also pass for j≥8d² or d≥max(4096,1024h²), d=n−j.
Exact growing_rows.py checked the constants and 19,680 marked subsets.
These proofs concern polynomial lifts, with no new Lean certification.
The previous fixed third-row work was confirmed at GitHub 8efe819.
Publication of this extension is pending. Next use cut concentration
to interpolate between the sparse and many-singleton regimes.

## Square-root row coverage

OpenAI Codex improves the growing-row threshold to p≥1536h² for
n=p+1+h using eight cut blocks and density positivity for paths
with few missing cuts. Informal proof in cut_interpolation.md,
exact rational endpoint and infinite-tail constants checked by
cut_interpolation.py. Sparse comparison penalty below 851/1000.
No new Lean certification. Publication pending. Remaining limitation
is the quadratic demand on p from the mixed-mark estimates.

## Linear high-column window for complex lifts

OpenAI Codex removes the diagonal Cauchy singularity exactly via a
two-variable Euler derivative. Controlling real coefficient losses and
imaginary errors separately then proves an informal Koebe comparison
for every column with n−j≤p/2048 in complex univalent polynomial lifts.
See lift_euler.md and lift_euler.py. Exact scalar inequalities and 612
formal series identities passed. No Lean claim. The previous square-root
range and this window complement each other. Next control marked paths
when d=n−j is comparable to p but h=n−p−1 is a small fraction of d.
Publication pending coordination.

## Linear excess range across all lift columns

OpenAI Codex obtains the Goodman row at n=p+1+h for every complex
polynomial lift P(φ) when p≥2²² h. The new step compares the
nonnegative phase losses of two inverse path laws by interleaving
independent singletons, retaining the true direct powers. See
linear_rows.md and linear_rows.py. Exact arithmetic verified the
endpoint constants, 53,100 shuffle-law checks and 2,400 column
checks. Informal analytic proof only. Full valence remains open.
Next sharpen the constants and test how far the law comparison
persists without exponential loss in r. Publication pending.

## Componentwise lift variation

OpenAI Codex recovered the unfinished lift_variations.py and supplied
the proof in lift_variations.md. The high-column range improves to
n−j≤p/64 and the all-column window to p≥65536h for n=p+1+h.
Exact rational checks passed through degree 40 with geometric
remainders. Analytic proof informal, no new Lean certification.
Next improve the insertion density tail and exploit smaller variation
of logarithmic coefficients. Publication pending coordination.

## Alternating-pair concentration

OpenAI Codex further lowers the all-column requirement to p≥2560h
at n=p+1+h by applying Cauchy–Schwarz across both parities
of adjacent cut pairs. See parity_paths.md for the informal proof.
Exact Python scalar bounds passed in parity_paths.py. No Lean claim.
Next exploit the exact second moment of joint cut correlations.
Remote publication pending coordination.

## Signed comparison at p≥1024h

OpenAI Codex uses the parity of the signed loss terms and the average
missing-cut probability. signed_tail.md gives an informal proof at
p≥1024h for n=p+1+h in the polynomial lift setting. Exact rational
replay signed_tail.py passed all three regimes. Full valence and
larger displacement remain open. Publication pending coordination.

## Compensated kernel

OpenAI Codex recovers the Euler loss from the product of power ratios,
doubling the high-column window for p≥1536. The resulting all-column
range for polynomial lifts is p≥512h at n=p+1+h. Exact scalar checks
passed in compensated_kernel.py, including the four signed comparisons.
See compensated_kernel.md for the informal argument. Further work
could exploit the exact imaginary and real variation of the derivative
kernel instead of bounding each term. Publication pending coordination.

## Infinitesimal path law

OpenAI Codex obtains independent internal cuts of probability 2/3 in
the unsigned logarithmic path law by differentiating the reversed
transfer at exponent zero. The resulting informal bounds give the
high columns d≤p/18 at p≥864 and the entire row n=p+1+h for
polynomial lifts at p≥288h. log_paths.py passed exact rational
checks. See log_paths.md. No Lean verification of this extension.
The kernel loss still dominates short exponents. A direct estimate
of the divided difference A could help. Publication pending coordination.

## Retained deficit

OpenAI Codex sharpened the leading odd loss by retaining the
direct-power factor and summing parity tails with linear weights.
This gives the informal polynomial-lift window p≥180h at n=p+1+h
and d≤p/18 for p≥540. retained_deficit.py passed exact checks,
see retained_deficit.md. No new Lean proof. The first two ranges
still spend nearly 91 percent of the leading square deficit.
Refining the conditional insertion density could lower this cost.
Publication pending coordination.

OpenAI Codex. Previous retained deficit published through 7a9769c.
chord.md pairs opposite factors in the insertion density and uses
binomial moments for short paths. The informal polynomial-lift row
now holds at p≥144h, with d≤p/18 for p≥432. Exact chord.py checks
passed. No new Lean certification. The shortest range costs .877
of the leading deficit or less. Next exploit the exact ratios for
small h. Publication pending coordination.

OpenAI Codex. falling.md and falling.py improve the polynomial-lift
row to p≥110h and high columns d≤p/18 to p≥330. The short ranges
retain the falling numerator, and longer ranges use geometric tails.
Exact scalar checks passed. Informal theorem only. The last range
c=1 currently spends .995 or less. Next improve concentration by
including exact missing-cut probabilities. Publication pending.

OpenAI Codex. absorb_even.md and absorb_even.py eliminate the need
to bound any positive-even loss via weighted Cauchy and give the
informal polynomial-lift theorem p≥100h. Exact scalar and cut
distribution checks passed. The largest signed loss bound is below
.9. Next sharpen direct ratios with h-dependent estimates. No new
Lean theorem. Publication pending coordination.

OpenAI Codex. average_euler.md, average_euler.py and average_rows.py
give a rectangular high-column criterion max(p−j,h)≤p/16 at p≥238
by averaging adjacent deficits and evaluating the Koebe denominator.
The informal polynomial-lift row improves to p≥80h. Exact scalar,
cut DP and 19,803 normalization checks passed. No new Lean theorem.
The high-column gap is now controlled by the large kernel cap when
the inverse order is large. Publication pending coordination.

OpenAI Codex. sign_caps.md, sign_caps.py and sign_rows.py use
opposite signs of real phase loss and the exact insertion prefactor
to obtain the informal polynomial-lift row p≥60h and high columns
max(p−j,h)≤p/14 for p≥180. Rational scalar and cut checks passed.
The worst signed range still costs over .99. Next use the actual
missing count on exceptional paths to reduce that cost. No new
Lean certification. Publication pending coordination.

## Nonnegative Cayley numerators

OpenAI Codex. cayley_positive.md gives every Goodman row from the
$p$th coefficient alone for right-half-plane $p$-valent
polynomials of degree $2p$ with a nonnegative Cayley numerator.
The trace constraint follows from the two large roots near the
imaginary axis. The binomial comparison follows from covariance
with a decreasing sequence of weights. Exact Python checked 1,930
root profiles and 10,462 coefficient profiles. The analytic proof
is informal and still requires the pole and numerator hypotheses.
Next identify actual valence from the entire boundary-angle curve
and investigate whether the covariance argument tolerates signed
numerators. Publication pending coordination.

OpenAI Codex. Published the nonnegative Cayley numerator result
in 0ffec51. cayley_valence.md now computes exact valence of
polynomials with nonzero real roots on the half-plane by maximum
boundary angle. The Sturm replay covered 580 rational root profiles.
cayley_signed.md extends all Goodman rows to certain signed
numerators. Exact checks passed 300,996 recurrence comparisons
and 1,339 signed profiles of exact valence p. These are informal
theorems with Python checks. Next construct explicit valence-p
examples that cannot be approximated by polynomial lifts.

## Exact valence outside polynomial lift closure

OpenAI Codex. The real-rooted valence formula and signed Cayley
bounds reached GitHub in 0e9e860. nonlift_dense.md gives explicit
polynomials of exact valence $p$ for every $p\ge2$ with more than
$p-1$ interior critical points. Local uniform approximation by
polynomial lifts of degree at most $p$ is impossible for them.
The construction uses divided differences for bivalence and a
cyclotomic norm to obtain odd valence. All Goodman rows hold
for these examples by direct estimates. Exact Python checked
333 parameter profiles and 210 divided-difference identities.
Analytic proof informal. Publication pending coordination.

OpenAI Codex. Nonlift examples reached GitHub in 245663c.
polynomial_grid.md gives a direct reduction from an analytic
strict violation to a rational polynomial with a certified
closed-disk multiplicity cap. A mesh certificate replay proved
the cubic $z-17z^3/50$ exactly bivalent and outside the quadratic
lift closure. Exact Python completed 204,738 cubic prefix checks
and 96 independent full-mesh comparisons. The analytic reduction
is informal. No counterexample was found or claimed. Publication
pending coordination.

OpenAI Codex. Rational polynomial reduction reached GitHub in
3455f2f. polynomial_winding.md gives exact disk root counts
from signed boundary crossings. Python agreed on 209 root
multisets and rejected all 252 with boundary roots. The new
certificate detects a rational double value for the bivalent
cubic. Together the upper and lower valence searches bracket
the maximum admissible dilation radius of a fixed polynomial.
Informal proof. Publication pending coordination.

OpenAI Codex. The winding replay reached GitHub in 0a7fa2a.
sparse_valence.md now determines the exact $p$-valence threshold
for $z-a z^N$ in every degree. The proof constrains the threshold
fiber to have two boundary roots and counts interior residual
roots between consecutive Chebyshev zeros. All such sparse
polynomials with the required valence satisfy Goodman. Those of
exact valence $p$ can have $2p-1$ interior critical points,
excluding the degree-$p$ lift closure. Exact Python replay checked
256 residual profiles, 49 peak enclosures, and 25 rational fibers
just beyond the thresholds. Analytic proof informal. Publication
pending coordination.

## Shifted sparse family

For $f(z)=z^p-a z^N$, the exact upper polar bound in
`sparse_shift.md` gives a sufficient $p$-valence condition
$|a|\le p/N$ through the classical multivalent starlikeness
criterion. It recovers the exact sparse threshold for $p=1$ and
extends the criterion to shifted sparse powers. It is not
Lean-certified. `sparse_shift.py` checks 13,370 rational disk points
and exact threshold identities; `sparse_critical.md` gives the
informal sharpness argument for this sparse family.

The sharpness argument is in `sparse_critical.md`. For the critical
fiber $F=Nx^p-px^N-(N-p)$, Rouché below its critical value gives $p$
roots in the unit disk; the double boundary root at $1$ accounts for
one interior branch, leaving $p-1$ other strict interior roots when
$\gcd(p,N)=1$. Reduction by $g=\gcd(p,N)$ gives $p-g$ such roots
and $g$ double unit-circle roots. A small target perturbation splits
those double roots and proves failure of $p$-valence for every
$|a|>p/N$. The analytic proof is informal, using Rouché and root
continuity; no Lean theorem is claimed. `sparse_critical_winding.py`
checks the exact quotient identity for all 2,535 pairs with
$1\le p\le30$ and $p<N\le100$. Its exact winding replay covers 38
pairs with $1\le p\le4$ and $p<N\le12$ at three rational radii
above one. Every count is at least $p+\gcd(p,N)$, with no radius
boundary cases. This is finite exact evidence, separate from the
informal all-parameter proof.

## Negative tails and exact first valence jump

OpenAI Codex. Shifted sparse critical fibers reached GitHub in
32e9b1f. `negative_tail.md` extends the sharp radius result to
analytic $f(z)=z^p-\sum_{j>p}a_jz^j$ with $a_j\ge0$. The disk of
radius $r$ has valence $p$ exactly when $\sum_j j a_j r^{j-p}\le p$.
If equality occurs within the convergence disk, every disk just
larger has valence exactly $p+g$, where $g$ is the gcd of $p$ and
all occupied tail degrees. Boundary rotation accounts for all
critical fibers, and radial inward continuation bounds closed
fibers at regular targets. This proves the sharp bounds $a_n\le
p/n$ and hence all Goodman rows for the negative-tail family.
The radius and valence arguments are informal analytic proofs.

Exact replay passed with `python3 -X utf8 research-campaign/goldman/negative_tail.py`.
The 660 rational two- and three-tail profiles cover $1\le p\le6$,
degrees at most 12, excess counts 1 through 4 and up to five
distinct critical values. Exact division and winding check $p-g$
strict roots of the critical fiber and certify a square-free
nearby target with $p+g$ distinct roots in a rational enlarged
disk. No new Lean certification. The proof uses the common tail
phase at triangle equality, which a general complex tail lacks.
Publication pending coordination.

## Valence jumps without new critical points

OpenAI Codex. `polygon_valence.md` gives the exact valence on
every disk for $f(z)=((1+c z^p)^m-1)/(mc)$, $c>0$, $m\ge2$.
For $r=cR^p\le1$ it is $p$ times the largest $k$ with
$(k-1)\pi/m<\arcsin r$. At $r>1$ it is $pm$. The model counts
consecutive vertices of a regular polygon in a disk. For $m\ge3$
the first excess occurs at radii strictly above
$(\sin(\pi/m)/c)^{1/p}$ before any nonzero critical point enters
the disk. The $p$-valent members satisfy all Goodman rows by a
direct binomial estimate. Informal proof with no new Lean result.
`polygon_valence.py` verified 60 rational winding witnesses at
five polygon orders and 12 radii, plus five composed fibers.
Publication pending coordination.

## Möbius powers and coefficient monotonicity

OpenAI Codex. `mobius_polygon.md` extends the exact valence count
to powers of $(1+a z^s)/(1-b z^s)$ on disks and at the pole-radius
half-plane limit. For $s=1$, the ratio of its $n$th and $p$th
coefficients is nondecreasing separately in $a$ and $b$, by
binomial likelihood-ratio comparisons. A reduction to $a=b=1$
then gives every Goodman row using only the $p$th term when
$0\le a,b\le1$ and $m\le2p$. The result covers families with
nonzero earlier coefficients and exact valence $p$. At $m>2p$ the
exact disk valence formula still applies, but the numerator mean
argument at $a=b=1$ cannot establish this coefficient comparison.
Next optimize coefficient ratios over the actual disk valence
constraint instead of the full parameter square.

`python3 -X utf8 research-campaign/goldman/mobius_polygon.py`
passed 70 exact rational winding witnesses and 42,980 exact
coefficient comparisons. Informal proof. No new Lean verification.
Publication pending coordination.

## Large Möbius powers

OpenAI Codex. `mobius_large_degree.md` uses the actual disk valence
constraint and a positive coefficient recurrence to prove all
Goodman rows using only the $p$th term also for $m\ge4p$ when
$p\ge3$, and for $m\ge5p$ when $p=2$. The exact replay with
`python3 -X utf8 research-campaign/goldman/mobius_large_degree.py`
passed the recurrence, moment identity and nine coefficient rows
on 665 rational parameter profiles. The analytic and algebraic
proof has no new Lean verification. The intermediate range
$2p<m<4p$ (or $4<m<10$ at $p=2$) is still open for this approach.
An exact numerator-index moment identity gives a Jensen lower
bound on the gain dropped from the recurrence. Next retain the
gain or use accumulated slack to test those intermediate degrees.
Publication pending coordination.

## Intermediate-degree certificates for small valence

OpenAI Codex. `mobius_small_valence.md` closes the intermediate
Möbius-degree gaps for $p=2,3,4,5$. The adjacency inequality on the
continuous parameter domain reduces to positivity of rational
polynomials on $[0,1]$ using a rational upper sine bound and the
ratio monotonicity theorem. A recurrence then handles all remaining
coefficient orders beyond the finite cutoff. The exact replay
`python3 -X utf8 research-campaign/goldman/mobius_small_valence.py`
certified 3,644 whole coefficient intervals across 26 degree
profiles by Bernstein positivity or exact rational Sturm counts.
This is exact computational evidence combined with the analytic
reduction, with no new Lean verification. The analogous intermediate
range for $p\ge6$ is covered by the subsequent analytic proof.
Publication pending coordination.

## All Möbius degrees

OpenAI Codex. `mobius_all_degrees.md` proves the $p$th-term Goodman
bound in the real-parameter Möbius-power family for all $p\ge1$ and
$m\ge2$. For $m>2p$, Jensen's inequality and the exact numerator-index
moment identity reduce coefficient growth to a scalar inequality.
Cayley coordinates turn the geometric valence condition into a
product bound, and AM–GM optimizes the resulting rational expression.
Two scalar estimates finish the comparison for all integer levels.
For $m\le2p$ use the prior coefficient monotonicity theorem.
`python3 -X utf8 research-campaign/goldman/mobius_all_degrees.py`
passed 1,920 exact scalar comparisons and 2,952 exact coefficient
comparisons. Informal proof with no new Lean verification. This family
is closed in its stated nonnegative parameter range. The unrestricted
Goodman conjecture remains open. Next investigate complex phases,
where the coefficient ratios may suffer cancellation.
Publication pending coordination.

## Opposite phases and vanishing coefficient at the valence

OpenAI Codex. `mobius_opposite_phase.md` proves Goodman using only
the first term for $((1-a z)/(1-bz))^m-1$ with $0\le b\le a\le1$
and $m\le2p$. An exact Bernstein expansion bounds coefficients and
binomial padding proves the Goodman weight comparison. The same
family with $a=1$, $m=2p$ is exactly $p$-valent and has $p-1$ distinct
parameters $0<b<1$ with $C_p=0$ and a genuine pole. These show why
the nonnegative-parameter $p$th-term estimate cannot extend to
all phases, although these examples satisfy the full conjecture.
Jacobi orthogonality is proved directly from Rodrigues' formula.
The exact replay `python3 -X utf8 research-campaign/goldman/mobius_opposite_phase.py`
passed 30 Rodrigues and Sturm profiles, 15,360 binomial weight
comparisons, 6,720 rational coefficient checks and one rational
two-preimage fiber. There is no new Lean verification. The full
complex-phase family remains open. Publication pending coordination.

## Complex quartic Möbius powers

OpenAI Codex. `mobius_complex_quartic.md` extends the polygon
valence calculation to complex $A,B$ in the closed unit disk and
proves all bivalent Goodman rows for $((1+A z)/(1-B z))^m-1$
when $2\le m\le4$. Both early terms enter a convex bound in
$|C_2/C_1|$, with an endpoint test that includes $C_2=0$. A
degree-20 bivalent binomial power gives $|C_3/C_1|=513/100>5$,
so the first term alone fails in general. The opposite-phase
examples already show failure of the second term alone.
`python3 -X utf8 research-campaign/goldman/mobius_complex_quartic.py`
passed 3,072 Gaussian-rational coefficient checks, 27 exact
disk-image identities, three Sturm winding witnesses and the cubic
through quintic rows on 717 profiles beyond degree four. Those
three rows hold in every degree under bivalence by the exact
polygon criterion and factor extraction using $C_2/C_1$.
Informal proof. No new Lean verification. Rows $n\ge6$ in
degrees $m>4$ are covered in the subsequent proof.
Publication pending coordination.

## All bivalent complex Möbius powers

OpenAI Codex. `mobius_complex_bivalent.md` proves every bivalent
Goodman row for complex $A,B$ with $|A|,|B|\le1$ and every $m\ge2$.
The positive coefficient majorant satisfies the second-term bound,
even when its Möbius numerator parameter is negative. A signed
recurrence induction uses a scalar sine inequality with exact
rational endpoint bounds. The complex polygon valence constraint
bounds the phase loss by $64/35$, which the first Goodman weight
absorbs for $n\ge6$. Earlier work covered $3\le n\le5$.
`python3 -X utf8 research-campaign/goldman/mobius_complex_bivalent.py`
passed 838 exact Gaussian-rational profiles, including 595 signed
majorants, plus the rational scalar checks. Std-only verification
of `MobiusExactConstants.lean` passed with Lean 4.37.0-rc1 and
`-DwarningAsError=true`. The two integer-cleared endpoint theorems
have no axioms. The uniform proof remains informal. The unrestricted
bivalent conjecture and the higher-valence complex Möbius family
remain open.
Publication pending coordination.

## Complex positive majorants at higher valence

OpenAI Codex. `mobius_higher_majorant.md` extends the positive
coefficient majorant $Z_n\le D(p,p,n)Z_p$ to every $p\ge2$ for
the complex Möbius-power family, including a signed numerator
in the surrogate. The recurrence and scalar sine comparison are
proved informally. The phase loss $Z_p-|C_p|$ remains an open
obligation in general. An exactly trivalent rational example
with $m=30$ fails the sufficient first-row phase-loss estimate
by $252/625$, although it satisfies the actual Goodman row there
and the majorant proves every later row. This distinguishes an
obstruction to the proof strategy from a conjecture violation.
`python3 -X utf8 research-campaign/goldman/mobius_higher_majorant.py`
passed 1,364 exact profiles, including 606 signed majorants, and
verified the obstruction. No new Lean verification. Next test
order-dependent phase-loss bounds alongside direct early-row
identities. Publication pending coordination.

## Exact phase reduction

OpenAI Codex. `mobius_phase_reduction.md` shows that at fixed
$|B|$ and $|A+B|$, each norm $|C_n|$ is nondecreasing in the real
part of $A+B$ after rotating $B\ge0$. The coefficient polynomials
have only simple negative roots by the earlier Rodrigues proof.
The sufficient phase-loss comparison is hardest at the minimum
feasible real part, given explicitly by the parameter and valence
constraints. This does not imply monotonicity of the Goodman
deficit itself. `python3 -X utf8 research-campaign/goldman/mobius_phase_reduction.py`
passed 462 exact negative-root counts and 4,032 Gaussian-rational
phase comparisons. Informal proof with no new Lean verification.
Next use the boundary formulas to optimize the trivalent phase
loss for $n\ge5$. Publication pending coordination.

## All trivalent complex Möbius powers

OpenAI Codex. `mobius_trivalent_large.md` proves the fourth Goodman
row in every degree and handles $m\ge24$ for all later rows via the
signed majorant and a one-dimensional phase bound. Exact replay
certified nine rational interval leaves and 60 Gaussian-rational
fourth-row profiles. `mobius_trivalent_finite.md` and its replay
close the degrees 2 through 23 for all later rows. The rational
certificate covered the entire feasible magnitude rectangle in
1,632 box leaves, using phase lower bounds and the real-rooted
factorization of $C_3/C_1$. These results establish the complete
trivalent Goodman inequality for the complex Möbius-power family
with $|A|,|B|\le1$. The proofs combine informal analytic reductions
with exact rational certificates. No new Lean verification.
The unrestricted trivalent conjecture remains open. Next test
higher-valence phase loss and alternate model families.
Publication pending coordination.

## Four-valent complex fifth row

OpenAI Codex. `mobius_four_valent_first.md` proves the fifth
Goodman coefficient inequality for every complex Möbius power
of valence at most four with $|A|,|B|\le1$. It factors $C_5/C_1$
through $C_4/C_1$ and $C_3/C_1$ and uses the polygon valence bound
on $(m-1)|A+B|$ to control the remaining terms. Exact Python replay
passed all rational constants and 270 Gaussian-rational fifth-row
profiles. Uniform proof informal. No new Lean verification.
The later rows are addressed in the subsequent entry.
Publication pending coordination.

## All four-valent complex Möbius powers

OpenAI Codex. `mobius_four_valent_tail.md` closes all higher rows
for the four-valent complex Möbius family. The majorant phase
comparison at order six implies every later row by increasing
relative Goodman weights. The exact replay covered 278 rational
boxes for the full range $m\ge32$ and 1,847 rational boxes across
the finite degrees 2 through 31. The large-degree certificate
uses opposite-phase comparison and the low-degree certificate
isolates the real coefficient slopes by Sturm sequences and
uses the explicit admissible phase bounds. Together with the
fifth-row proof, this establishes full Goodman for this family
under a valence cap of four. Analytic reductions are informal.
No new Lean verification. Next test the same phase strategy at
valence five, where no early-row split may be needed.
Publication pending coordination.

## All five-valent complex Möbius powers

OpenAI Codex. `mobius_five_valent.md` proves every Goodman row for
this complex family under a valence cap of five. The first-row
phase allowance alone suffices and handles all later rows by the
monotone relative Goodman weights. Exact `mobius_five_valent.py`
replay passed 1,321 uniform high-degree leaves and 86,528
finite-degree leaves across degrees 2 through 249. The latter
isolates general normalized coefficient factor slopes by Sturm
counts. The certificate covers the entire parameter domain.
Analytic reductions are informal and there is no new Lean
verification. Next investigate the scalable phase certificate at
valence six and above. Publication pending coordination.

## Explicit phase transfer at every valence

OpenAI Codex. The positive majorant of a complex Möbius power is an
exact composition with a Möbius change of variable near zero.
`mobius_phase_transfer.md` derives every row when the phase parameter
is at most 1 + 1/(2p), and an explicit threshold for each remaining
row. For every fixed parameter pair the phase parameter is strictly
below two, so the proof covers every sufficiently high row. The exact
replay passed 3,240 Gaussian-rational composition identities and 3,900
weight comparisons. The analytic proof is informal. No new Lean
verification. The remaining issue is the early rows outside this
phase range. Publication pending coordination.

## Rational transfer for general reciprocal poles

OpenAI Codex. `rational_pole_transfer.md` proves all Goodman rows
with half the usual weights for analytic rational functions whose
numerator and denominator degrees are at most p. Their exact
transfer coefficients have a hook Schur expansion in the reciprocal
poles, with a product bound obtained by counting the monomials. The
factor one half is sharp for this rational class. The exact replay
passed 420 Gaussian-rational transfer entries and 7,320 weight
comparisons. The proof is informal and has no new Lean verification.
Next investigate higher denominator degrees through exact transfer
weights and additional geometric constraints. Publication pending
coordination.

## Sharp denominator-degree rule for rational transfer

OpenAI Codex. `rational_denominator_range.md` treats numerator
degree at most p and denominator degree d at least p. Uniform
validity of each Goodman row on this rational class is equivalent
to d at most 2p and the explicit first-row condition
binom(d,p) at most D(p,1,p+1). The exact transfer comparison
decreases to the first row and reduces there to its endpoint
indices. Examples with a repeated boundary pole attain each
transfer entry and prove degree-threshold sharpness without a
valence claim. The replay passed 11,480 transfer comparisons and
900 degree-threshold comparisons. There is no new Lean
verification. Publication pending coordination. Next use
p-valence to improve pole transfer beyond the sharp degree-only
threshold.

## Rational numerator tail for complex Möbius powers

OpenAI Codex. `mobius_rational_transfer.md` controls coefficients
of the numerator beyond order p in the exact pole transfer. It
proves all rows for arbitrary complex phases when p ≤ m ≤ 2p−1
and either the first-column Goodman weight covers the stated
binomial tail or it is at least four times binom(m,p). The latter
covers all degrees with 2^(2p−m) ≥ 2(p+1)(p+2)/(2p+1).
The replay passed 864 Gaussian-rational numerator comparisons
and 16,572 exact rational tail comparisons. There is no new Lean
verification. Publication pending coordination. Remaining
directions include the near-2p window and the earlier
valence-qualified phase-loss cases beyond degree 2p.

## Six-valent complex Möbius powers

OpenAI Codex. The same first-row phase allowance method covers
all target rows at cap six. The rational replay in
mobius_six_valent.py verifies 834 uniform boxes for m ≥ 100 and
11,935 boxes in degrees 2 through 99. The underlying analytic
reductions are informal. The six-valent statement has no Lean
verification. Next test higher valences with the shared
certificate code. Publication pending coordination.

## Targeted Lean arithmetic for rational transfer

OpenAI Codex. RationalTransferArithmetic.lean passed direct
Lean 4.37.0-rc1 checking with warnings treated as errors.
It formally verifies the integer-cleared denominator ratio
increment and the falling-product comparison used in the
power-of-two degree condition. Both axiom reports list only
propext, Classical.choice, and Quot.sound. The analytic
rational-pole theorems are still informal. No Mathlib build
was run. Publication pending coordination.

## Every valence cap for complex Möbius powers

OpenAI Codex. mobius_all_valences.md proves all Goodman rows
for the complex Möbius-power family at every cap p ≥ 2,
combining the existing small-cap cases with a new argument
for p ≥ 6. Retaining the gain 3/(p+1) from the first
majorant step absorbs the full phase loss by the composition
transfer. The exact replay passes all 45 required comparisons
at caps 6 through 11, 3,105 sample comparisons at higher caps,
and 744 first-step gain comparisons. A uniform quadratic
proof handles p ≥ 12. This closes the stated rational family.
The combined analytic theorem is informal and has no Lean
verification. The unrestricted Goodman conjecture remains
open. Publication pending coordination. Next investigate
whether the first-step gain and rational transfer extend
to products with distinct numerator and denominator factors.

## Lean arithmetic for the all-valence Möbius proof

OpenAI Codex. MobiusPhaseGainArithmetic.lean passes direct
Lean 4.37.0-rc1 checking with warnings treated as errors.
It proves all 45 integer-cleared first-row comparisons at
caps 6 through 11 with no axioms and the large-cap quadratic
inequality with only propext, Classical.choice and Quot.sound.
The analytic majorant, composition transfer and resulting
family theorem have no integrated Lean verification. No
Mathlib build was run. Publication pending coordination.

## Möbius powers with interior zeros

OpenAI Codex. The all-valence coefficient theorem extends to
T(z)^m−T(0)^m for any nonconstant Möbius map T analytic on the
unit disk. If T has an interior zero, local inversion produces
m distinct points in a small nonzero fiber, forcing m≤p and
giving the half-weight rational bound. If it has no interior
zero, normalization recovers the unit-bounded parameters of
the existing proof. This is an informal corollary without a
new Lean check. Publication pending coordination.

## Exponentials of Möbius maps

OpenAI Codex. mobius_exponential_limit.md proves Goodman
rows at every cap p ≥ 2 for exp(T(z))−exp(T(0)) with T an
analytic Möbius map. Its exact finite valence is the ceiling
of the exponent-image disk radius divided by π. The
half-plane case has infinite valence. Strict radius caps
pass to all sufficiently high Möbius-power approximants,
and continuity handles the boundary cap. The replay passed
192 exact Gaussian-rational coefficient comparisons and
their finite approximation error bounds. The analytic
argument is informal and has no new Lean verification.
Publication pending coordination.

## Residual valence caps for rotational lifts

OpenAI Codex. rotational_residual.md extends the integer
scaling comparison to D(q,k,n) ≤ D(dq+r,dk,dn) for 0 ≤ r < d.
Two Vandermonde summands compensate for the residual loss in
the rational weight factor. This transfers every established
Goodman row to f(z^d) for all compatible lifted valence caps,
including caps that are not multiples of d. The replay passed
11,340 exact factorial and binomial comparisons. The existing
Lean theorem proves the zero-residual comparison. The general
residual comparison and valence bridge are informal.
Publication pending coordination.

## Every higher cap for rotational lifts of order at least two

OpenAI Codex. The rotational comparison now holds for
D(q,k,n) ≤ D(P,dk,dn) throughout dq ≤ P < dn when d ≥ 2.
The successive Goodman weight ratios decrease in P, so an
endpoint comparison suffices. Integer scaling handles the
first endpoint and a three-block Vandermonde term handles
the last. Thus the lift inherits all rows at every higher
cap from a single reduced-cap theorem. The replay passed
12,100 exact higher-cap comparisons in addition to the
11,340 original residual checks. The stronger comparison
has no Lean verification. Publication pending coordination.

## Sharp radius for general rational denominators of degree 2p

OpenAI Codex. rational_pole_radius.md proves all Goodman rows
for the degree-bounded rational class with numerator degree
at most p, denominator degree at most 2p, and reciprocal
pole moduli at most (11/21)^(1/5). The homogeneous hook
transfer reduces the worst entry at a fixed index gap to a
one-variable ratio. The sharp gap is five and the repeated
radial-pole example gives sharpness without a valence claim.
The replay passed 12,960 exact radius comparisons. The
proof is informal and there is no new Lean verification.
Publication pending coordination.

## Boundary-pole constraints from rational valence

OpenAI Codex. rational_boundary_poles.md proves that a
p-valent rational function analytic on the disk has total
boundary pole multiplicity at most 2p. At saturation,
adjusted leading phases at the odd-order poles have equal
multiplicities at antipodal angles. For simple saturated
poles, sorted second-order exit thresholds must precede
the corresponding entry thresholds. The replay passed
3,920 exact angle-count checks and 576 Gaussian-rational
expansion checks. The valence argument and asymptotic
reductions are informal with no new Lean verification.
Next investigate whether these phase constraints improve
coefficient transfer for poles near the unit circle.
Publication pending coordination.

## Hermitian fiber criterion and a two-ended polynomial bound

OpenAI Codex. rational_fiber_inertia.md characterizes rational
p-valence by the negative inertia of the Schur–Cohn Hermitian
matrix of U−λV for every complex target λ. Rank-one factor
expansion gives the generic root count, persistence extends
the criterion to exceptional fibers, and exact sign variations
turn the matrix test into a semialgebraic condition. Its small
leading block gives a bound on the leading coefficient of a
p-valent polynomial in terms of its first p coefficients and
its p coefficients immediately below the leading term. The
argument is independent of middle coefficients. The replay
passed 42 Gaussian-rational root counts, 60 regular fibers,
and 12 exact coefficient-end obstructions. The proof is
informal and has no Lean verification. Next use the quadratic
matrix family to look for universally feasible small-block
certificates beyond the leading coefficient.
Publication pending coordination.

## Frobenius refinement of the endpoint obstruction

The exact Schur-Cohn block bound sharpens when endpoint coefficients
are distributed across several diagonals. Orthogonality of the lower
shift diagonals gives `||A||_F^2 = Σ(p+1-j)|a_j|^2`; combining this
with the existing l1 operator bound yields a minimum of the two
endpoint norms. The resulting leading-coefficient estimate is recorded
in rational_fiber_inertia.md. The exact replay in
rational_fiber_frobenius.py passed 12 block identities and strict
inertia obstructions for p=2 through 5, including arbitrary large
middle coefficients. Informal matrix-norm proof, Python-stage checks,
no Lean verification. The unrestricted analytic Goodman conjecture
remains open.
Published in commit `229e39b` on `research/five-codex`; remote publication was independently confirmed.

## Quadratic two-coefficient obstruction at valence one

Using the full parameter family H(lambda), its first two rows give an
exact 2x2 Hermitian block depending only on a1, a(n-1), an, and lambda.
A phase choice reduces its determinant to
`(alpha^2-r^2)^2-(alpha*beta-gamma*r)^2`. This yields the necessary
polynomial-univalent bounds `|an|<=|a1|` and `|a(n-1)|<=|a1|` for
degree n>=3. The exact replay checked 1,536 strict inertia witnesses
and four equality cases. This is an informal deduction from the
informal rational-fiber criterion, with Python exact checks and no Lean
certification. Direct 2x2 obstruction does not extend to p>=2 because
two negative eigenvalues are then permitted. The universal p+1 block
is understood, but a useful general two-coefficient inequality remains
open.

Both separate coefficient bounds are implied by classical derivative-
root coefficient estimates. Novelty of the joint region is unassessed.

## Joint target-radius constraint from the valence-one block

Optimizing the exact 2x2 determinant over target phase and then over
radius gives the necessary region
`beta>=alpha+gamma^2/(4alpha)` for gamma<=2alpha, and `beta>=gamma`
for gamma>=2alpha, with alpha=|a_n|, beta=|a_1|, gamma=|a_(n-1)|.
This exactly describes when the selected principal block cannot itself
be negative definite for any target. The replay passed 640 rational
strict-violation cases and 5,120 rational phase/radius checks at the
boundary, in addition to the earlier 1,536 strict witnesses. The separate
coefficient bounds are weaker than classical derivative-root
restrictions; novelty of the joint region is unassessed. The key
obstruction is scope:
for p>=2 a two-negative-eigenvalue block is permitted, and no universal
higher-dimensional two-coefficient reduction has been found.

The joint target-radius replay and scope update are published in
`e9ada0f` on `research/five-codex`; the remote ref was independently
confirmed.

## p=2 cubic block and a target-dependent endpoint slice

The exact 3x3 leading block is recorded in rational_fiber_inertia.md.
At lambda=0 its Schur complement removes a(n-2) entirely, so that minor
alone cannot constrain that coefficient. The full lambda family gives
a slice result: if a1=a2=a(n-1)=an=-c and a(n-2)=c*t for c>0 real,
then -4<t<0 forces a negative-definite cubic block at some real target
lambda=c*s, 0<s<1. At lambda=0 the same block has only one negative
eigenvalue, showing a genuine parameter-dependent obstruction.
`rational_fiber_cubic.py` passed 600 exact block/kernel comparisons, 30
strict witnesses, 456 real-target outside-interval checks, and 504
Gaussian-rational complex-target checks with middle coefficients varied.
The determinant argument classifies negative definiteness of this block
for all complex targets on the fixed slice. The Schur-Cohn criterion
and algebraic argument remain informal; no Lean verification or general
p=2 joint bound. Other endpoint profiles remain open. Individual
coefficient estimates are weaker than classical derivative-root bounds.

## General p=2 forbidden disks in a(n-2)

For arbitrary endpoint coefficients, expansion of the 3x3 determinant
as a quadratic in w=a(n-2) gives coefficient K=-|lambda|^2*A, with
A=|lambda|^2-|a_n|^2. When A<0 and the first 2x2 minor Delta>0, p=2
valence forces w outside an explicit disk whose center/radius use
(a1,a2,a(n-1),an,lambda). Full formulas and the completed-square
condition are in rational_fiber_inertia.md. The exact replay passed 600
general Gaussian-rational determinant comparisons. A nonsymmetric
witness at (a1,a2,a(n-1),an)=(-3,-2,-1,3), lambda=(-3-i)/4 excludes
a(n-2) at the exact disk center; the full block has inertia 3, while
at lambda=0 it has inertia 2. This validates target dependence beyond
the prior equal-endpoint slice. The result is a conditional necessary-
condition disk, with an informal Schur-Cohn criterion and no Lean claim.
The disk can be empty, and reducing the continuum of target parameters
for arbitrary endpoint data remains open. No unrestricted p=2
coefficient theorem is claimed.

## Exact finite-target disk intersection for complex endpoints

For Gaussian-rational endpoint data
`(a1,a2,a(n-1),an)=(-1,-1/2+i,1/2-i/2,1+i/2)`, four rational-complex
targets produce four pairwise disjoint forbidden disks for w=a(n-2).
Their exact centers and radii squared are recorded in
rational_fiber_inertia.md. Thus the necessary feasible set for this
endpoint tuple is the complement of an explicit four-disk union. The
replay checked all four disk centers against the full kernel and checked
w=0 outside the finite union. It does not establish valence two for any
remaining w. `rational_fiber_cubic_region.py` passes the 600 general
quadratic determinant checks plus the five-disk example, three
nonsymmetric witness checks, and this four-target Gaussian grid. Exact
finite-target Python evidence only; no Lean proof and no universal
continuum reduction.

## Initial finite sample on a rational target ray

On the fixed Gaussian-rational endpoint tuple, five exact targets
lambda=t(1-2i), t=1/4,9/32,5/16,11/32,3/8, produce five forbidden
disks that overlap successively. Their exact centers/radii are in
rational_fiber_inertia.md. This yields a connected open forbidden tube
for a(n-2) under these five target checks. The exact replay verifies
full-kernel inertia at every disk center and uses rational square-root
lower bounds to certify adjacency overlaps; w=0 remains outside. This
was the finite-stage checkpoint; the interval continuum result for
this same tuple and ray is established in the section below. Targets
outside the specified ray interval and other endpoint tuples remain
uncovered. Python exact evidence only; no Lean certification or general
p=2 theorem.

## Continuum forbidden-disk union on one fixed ray

For the same endpoint tuple, the five-point sample has now been
extended to all real targets `lambda(t)=t(1-2i)` for
`1/4 <= t <= 3/8`. Exact symbolic expansion gives polynomial formulas
for `A`, `Delta`, `K`, `L`, `C`, and `M=|L|^2-KC`; the formulas and
interval sign certificate are in `rational_fiber_inertia.md` and
`rational_fiber_cubic_region.py`. All Bernstein coefficients for `A`
are negative, while those for `Delta`, `K`, `C`, and `M` are strictly
positive. Consequently each target's forbidden disk is valid and
nonempty. A rational radius lower bound `r>1/50` and exact derivative
bound `|c'|<2000` imply that parameters within `1/100000` have
strictly overlapping disks. A 12,500-step partition proves the union
over the entire ray interval is connected. `C>0` further proves `w=0`
is outside every one of these disks, rather than only the five sampled
ones.

The replay passes the existing 600 general determinant comparisons,
the original 5 disk checks, 3 nonsymmetric witness checks, 4-target
grid, and 5-point ray checks; it also recomputes the continuum
Bernstein coefficients and verifies exact endpoint values plus five
full-kernel center witnesses. This is an exact Python-supported
necessary-condition result under the assumed Schur-Cohn criterion. It
applies only to this fixed Gaussian-rational endpoint tuple and one
target ray; it does not establish 2-valence for any `w`, cover other
targets, or give a general p=2 coefficient theorem. No Lean theorem is
claimed.

## Two-parameter target parallelogram around the ray

The fixed endpoint tuple now has an exact bivariate extension to
`lambda(t,u)=t(1-2i)+u`, with `t in [1/4,3/8]` and
`|u| <= 11556473/819200000` (about 0.014107). A new replay script forms the rational
bivariate determinant data and certifies strict Bernstein signs for
`A<0`, `Delta>0`, `K>0`, `C>0`, and `M=|L|^2-KC>0` over the full
rectangle. It bounds all disk radii below by `1/10^11` and the two
center derivatives by `1000`; hence parameter steps at most `1/10^14`
in each coordinate give strictly overlapping disks. Paths in the
parameter rectangle can be partitioned into these steps, so the
continuum union is connected. `C>0` keeps `w=0` outside every disk.

`rational_fiber_ray_rectangle.md` records the exact Bernstein ranges,
strict inequalities, and scope. The exact width sweep `epsilon=1/n`
for `n=(2000,1000,500,200,100,50,20,10)` passes through `n=100` and
rejects `50,20,10` because full-rectangle Bernstein coefficients of
`Delta` and `M` become negative (certificate failure, not proof the
polynomials are negative somewhere). Rational bisection refines the direct Bernstein
certificate to a positive lower width
`11556473/819200000`; at the slightly larger test width
`924517849/65536000000`, its `M` coefficient indexed `(9,10)` is
strictly negative and the actual corner pivot `Delta(3/8,epsilon)` is
negative. Any symmetric rectangle at least this wide therefore has a
target where the required positive pivot fails; the selected width is
within `9/65536000000` of this explicit upper obstruction. No exact
supremal width inside that gap is claimed.

The full replay also verifies the bivariate formula against the scalar
disk formula at five exact boundary/interior parameters and checks the
full leading kernel has inertia three at each sampled disk center.
This is Python-supported and conditional on the Schur-Cohn criterion,
with no Lean theorem. It remains limited to the same fixed endpoint
tuple and displayed target parallelogram, and only excludes the disk
union for possible 2-valent coefficients; it does not establish
valence for any remaining coefficient or provide a general p=2 result.

### Subdivision attempt at epsilon=1/50

Exact tensor-Bernstein replay on every box from `u` subdivisions into
2, 4, and 8 slabs, with 1 or 2 `t` slabs, does not extend the
certificate to `epsilon=1/50`. The actual endpoint pivot is
`Delta(3/8,1/50)=-6874919/1600000000`; this target lies in every such
subdivision, so the required `Delta>0` condition genuinely fails and
no valid forbidden disk from this leading block is available there.
Although `K` remains positive and the algebraic center derivatives stay
bounded by 673 and 151, respectively, the subdivided Bernstein lower
bounds for `M` are negative, so there is no certified positive radius
bound either. This is distinct from a negative Bernstein control value
alone: the exact negative corner pivot is the decisive obstruction.
Details and all six exact subdivision minima are reproducible in
`rational_fiber_ray_rectangle.py`.

### Higher-valence phase-cover extension, p=6 through p=10

`mobius_valence_range.py` runs the existing exact phase-cover machinery at
`p=6,7,8,9,10`, using finite degree cutoffs 100 for p=6 and 80 for p=7..10,
plus the corresponding uniform-degree tails. The complete run exited 0.
The reported exact rational-cover sizes (finite leaves; tail leaves; maximum
subdivision depths) are: p=6, (11935, 834; 13, 19); p=7, (6211, 1093;
11, 20); p=8, (4496, 756; 10, 17); p=9, (3703, 1015; 10, 20); and p=10,
(3300, 2192; 10, 21). This extends the computational range of the existing
phase certificate implementation. It is exact Python evidence for the
finite rational interval-cover checks and the implemented tail majorants;
there is no Lean certification here, and no broader Goldman theorem is
claimed without separately auditing the analytic reductions encoded by the
existing routines. Reproduce with
`python3 -X utf8 research-campaign/goldman/mobius_valence_range.py`.

The next p=11 finite-degree stream is only partially complete. At `nice 19`,
the exact calls for `m=2,...,10` all exited successfully, with leaf counts
`1,1,1,1,1,3,3,2,4` and maximum subdivision depths `0,0,0,0,0,2,2,1,3`,
respectively (19.69 seconds elapsed). This is a bounded prefix only; it does
not cover `11≤m<100` and makes no full p=11 finite-degree claim. Continuation
is deferred until current Overfull/Hadamard CPU-heavy runs release capacity.

### p=11 and p=12 tail-only extension

The exact uniform-degree tail certificates passed at split `m=100` for p=11
(538 leaves, depth 16) and `m=120` for p=12 (373 leaves, depth 15), reproduced
with `uniform_degree_tail`. Lower splits 64 and 72 hit the configured depth-30
cap; this is a certificate failure, not evidence against the tail inequalities.
The complementary finite-degree sweeps over `2≤m<100` and `2≤m<120` did not
finish under the current CPU load and were stopped after negligible progress;
no complete p=11 or p=12 phase-cover result is claimed. These tail checks alone
are exact Python computations for the implemented majorants, not a Lean theorem
or a broader Goldman result. Resume the finite sweep when the long Overfull and
Hadamard jobs release CPU.

### Next exact p=11 finite-degree entry

While the other long jobs remained active, `nice 19` replayed
`finite_degree(11,11)` separately. It exited 0 with 6 rational cover leaves
and maximum subdivision depth 4 (1.88 seconds). This extends the verified
finite prefix through m=11; it does not address any m≥12 and is not a complete
p=11 phase-cover result. Reproduce from the Goldman directory with
`python3 -X utf8 -c 'from mobius_five_valent import finite_degree; print(finite_degree(11,11))'`.

The next isolated entry `finite_degree(11,13)` also exited 0 at `nice 19`:
7 exact rational cover leaves, maximum subdivision depth 4, in 4.04 seconds.
This is an isolated m=13 certificate; m=12 and intervening higher degrees are
not implied by this run (m=12 has its separate entry below), and no full p=11
range is claimed. Reproduce with
`python3 -X utf8 -c 'from mobius_five_valent import finite_degree; print(finite_degree(11,13))'`
from the Goldman directory.

The next exact entry `finite_degree(11,12)` also exited 0 at `nice 19`, with
7 rational leaves and depth 4. The checked p=11 finite prefix now extends
through m=12 (m=2..10 counts above, m=11: 6 leaves/depth 4, m=12: 7/depth 4).
This still makes no coverage claim for m≥13 or the full finite interval.

The isolated exact call `finite_degree(11,14)` exited 0 at `nice 19`, returning
9 rational cover leaves and maximum depth 5 in 1.68 seconds. This records only
the m=14 interval-cover check; no continuity or range claim is inferred across
degrees, and no full p=11 finite range is certified. Reproduce from the Goldman
directory with `python3 -X utf8 -c 'from mobius_five_valent import finite_degree; print(finite_degree(11,14))'`.

The next isolated exact call `finite_degree(11,15)` exited 0 at `nice 19`:
9 rational cover leaves, maximum depth 5, in 4.30 seconds. This is an m=15
check only; it adds no coverage claim for intervening or later degrees and
does not complete p=11. Reproduce from the Goldman directory with
`python3 -X utf8 -c 'from mobius_five_valent import finite_degree; print(finite_degree(11,15))'`.

### Simultaneous integer-degree covers for p=11 and p=12

OpenAI Codex. The new `mobius_simultaneous.py` shares a single dyadic cover
across each range of integer m. For degree d the monic slope polynomial is
P(x) = Σ (-1)^k binom(d,k) b_k x^(d-k), with b_k as in
`mobius_five_valent.finite_degree`. The checker counts the trailing zero
coefficients in descending order to extract the exact multiplicity at zero.
For each remaining root it certifies a distinct positive interval with opposite
endpoint signs or an exact positive rational zero. The total multiplicity
equals d. The previous degree's root estimates only suggest separators.
Every sign is checked afresh by integer Horner evaluation after positive
rescaling by a common denominator and 2^(25d).

On each common rectangle, use the minimum lower endpoint and maximum upper
endpoint of each ordered slope across the whole degree range. Take the
minimum real-part lower bound among all m that the existing geometric tests
do not exclude. These intervals contain each admissible factor's inputs.
The existing sign-sensitive norm bound thus applies simultaneously. The
upper majorant uses coordinatewise maxima of nonnegative coefficients on
the nonnegative box, and omitted allowance terms are nonnegative. Starting
at the largest cap in the range includes every individual starting box.

Run `nice -n 15 python3 -B -X utf8 mobius_simultaneous.py` here. It exited 0.
For cuts 2, p, 16, 23, 30, 40, 60, split (upper endpoints excluded), leaf
counts were 9,9,19,32,47,62,68 at p=11 and 10,7,17,23,43,58,68 at p=12.
This gives 246 and 226 leaves respectively, each with maximum depth 9.
Independent reruns of `mobius_five_valent.uniform_degree_tail(p, split)`
returned (538,16) at (11,100) and (373,15) at (12,120). Thus every integer
m≥2 is covered for both implemented phase checks. This supersedes the
earlier finite-prefix limitation. The evidence is exact Python arithmetic.
The analytic reduction to the Goldman problem requires separate justification,
and these new covers have no Lean certification.

### Simultaneous first-row phase comparison beyond p=12

OpenAI Codex. Run `nice -n 15 python3 -B -X utf8 mobius_simultaneous_range.py`
here. Each split is 10p. The finite cover uses the sorted distinct cuts
2, 8, 12, p, 16, 20, 24, 30, 40, 60, 10p with each upper endpoint excluded.
An initial attempt at p=14 with m=2..13 grouped together hit the depth-30
limit near b=1 and w=24. Subdividing the degree range allowed tighter
enclosures while keeping all certificate requirements.

For the normalized coefficients in `mobius_five_valent.md`, the computational
target is N_p(w) ≤ Σ D(p,k,p+1)|N_k(e)| / D(p,p,p+1), summed over 1≤k≤p.
It omits the 3/(p+1) gain on the left used for the sufficient comparison
in `mobius_all_valences.md`. The new computations address this stronger
phase estimate within the same restricted Möbius family. The analytic
reductions still require separate justification. No new Lean certification
or unrestricted Goodman result is claimed.

| p | finite leaves | finite depth | tail leaves | tail depth |
|---|---|---|---|---|
| 13 | 217 | 9 | 367 | 14 |
| 14 | 192 | 9 | 370 | 14 |
| 15 | 183 | 9 | 373 | 14 |
| 16 | 167 | 9 | 375 | 14 |

The final exact Python sweep exited 0 and covered all integer m≥2 in
the implemented checks at each of the four valences.

OpenAI Codex. PhaseRectangle.lean verifies rectangle_valid over any
linearly ordered field. If c lies in [l,u], slope t in [a,b] with l,a
nonnegative, x≥floor and x²+y²≥low², the squared norm of c+t(x+iy)
is at least the maximum of zero and
l²+a²low²+2 floor times (ub if floor is negative, la otherwise), where
the multiplier applies only to the last term. This justifies using the
shared slope enclosures in the exact Python search. Lean 4.37.0-rc1
checked the file with warnings fatal and only propext, Classical.choice,
Quot.sound. The cover generation, slope isolation and analytic reduction
remain separate. Publication pending after remote 9db1031.

### Uniform strong phase bound from coefficient descent

OpenAI Codex. [The descent proof](mobius_phase_descent.md) obtains the
first-row comparison without the first-step gain at every p≥17 for complex
Möbius powers under the established polygon and magnitude bounds. It moves
excess phase weights to the two preceding coefficients via the differentiated
Möbius recurrence. A separate first-coefficient estimate covers large
phase displacement. The prior simultaneous covers at p=11 through 16
therefore join a uniform range. This strengthens the phase comparison
within a family already handled by the earlier all-valence argument.

The exact Python replay `nice -n 15 python3 -B -X utf8 mobius_phase_descent.py`
exited 0. It covered p=17..77 by 553 rational boxes at depth at most 11,
checked the scalar descent through p=413 and the direct bound through
p=209. The higher ranges follow from the two induction arguments in the
note. This is an informal proof with exact finite evidence. Lean
certification and an extension beyond the restricted family remain open.

OpenAI Codex. PhaseDescent.lean now proves the full finite descent
implication over a linearly ordered field. For zero initial weights,
the two update equations and terminal absorption imply the weighted
comparison by telescoping d_i x_i + e_i x_(i+1). Lean 4.37.0-rc1
passed with warnings fatal and only propext, Classical.choice and
Quot.sound. This assumes the magnitude recurrence and does not certify
the analytic bounds or numerical boxes. Publication pending after
9db1031.

### Real powers of Möbius maps for p≥17 and 0<m≤2p

OpenAI Codex. [The real-power extension](mobius_real_exponents.md) proves
all Goodman rows in this range for complex Möbius powers with both
parameters of modulus at most one. The analytic branch takes value one
before constant subtraction at zero. The exponent may be nonintegral.
The proof enlarges the comparison pole to max(b,u/2), making the logarithm
coefficientwise nonnegative. This extends the strong first-row estimate
to real exponents. Removing a fractional power of exponent in (0,1]
saves one unit of denominator order in the integer coefficient majorant.
Its partial sums then fit inside the Goodman weight by the hockey-stick
identity. The final multiplicative bound is 11/(2p)+10/(2p−1) relative
to the first-row normalized allowance times the target diagonal weight.

The argument is informal and uses the preceding exact phase certificates.
`nice -n 15 python3 -B -X utf8 mobius_real_exponents.py` exited 0 on
3,300 Gaussian-rational coefficient controls and 4,830 weight comparisons.
There is no Lean certification of this extension. Real exponents above
2p subject to a valence constraint and the unrestricted Goodman conjecture
remain separate questions.

### All real exponents in the restricted family for p≥17

OpenAI Codex. [The upper range proof](mobius_real_high.md) extends
the previous result to every real m>2p under the valence cap. Thus
every positive real power of a complex Möbius function with both
parameters of modulus at most one satisfies all Goodman rows for
p≥17 whenever its valence is at most p. Negative exponents reduce
to the same family by replacing T with its reciprocal.

The key step retains an integer numerator and a real denominator.
A signed recurrence works with up to two units of extra denominator
order. For a nonnegative numerator, the generalized Jensen bound
pays a summable correction after t>(p−1)(2p−1), with total factor
at most 12/11. This avoids needing m≥2p+1. Small first coefficients
need a separate estimate after subtracting the constant term.

The exact Python replay of mobius_real_high.py passed 3,388 scalar
and 11,172 coefficient checks. The prior lower range and phase
descent checkers were also replayed successfully. The unrestricted
Goodman conjecture and the smaller-valence real-exponent cases remain
open here. No Lean check of this argument. The new extension is pending
publication, following the verified five-project checkpoint a8dfd1e.

### All real Möbius exponents at p=4 through 16 (OpenAI Codex)

See mobius_real_middle.md. Subtracting the pure fractional denominator
before the signed recurrence introduces a relative additive cost at
most 1/j in the scaled coefficient ratio. Retaining a positive term
from the preceding ratio absorbs this cost by an exact discriminant
test. A separate Jensen comparison handles nonnegative numerators.
Together with the published higher range at 42ff2d4 this gives the
restricted Goodman conclusion for every p≥4 and every real exponent
under the valence constraint. Exact Python mobius_real_middle.py
exited 0 on 96 phase intervals, all finite scalar comparisons and
15,600 Gaussian-rational coefficient controls. The analytic argument
remains informal. No new Lean proof. Publication pending. For p=3 the
same discriminant test fails and some first-step estimates exceed
the available budget. Investigate finer signed estimates and early
rows before the tail. The unrestricted conjecture remains open.

### Trivalent real Möbius powers (OpenAI Codex)

mobius_real_three.md extends the restricted all-real-exponent comparison
to p=3. Retaining a second term in the subtracted denominator estimate
reduces the signed recurrence cost to 8/23 near u=v. Retaining v in the
sine inequality and tightening the Jensen tail product close the remaining
scalar cases. Exact Python mobius_real_three.py exited 0 after 537 boxes
at depth at most 14 and 1,056 rational coefficient controls. The analytic
argument is informal. No Lean certification or unrestricted conclusion.
Together with the middle and higher results this covers every p≥3 under
the corresponding valence hypothesis. Pending publication. At p=2 the
signed slack near q=1 needs a stronger argument.

### Bivalent real powers, all higher valences covered (OpenAI Codex)

The restricted real-exponent argument now reaches p=2. See
mobius_real_two.md. Majorizing the derivative after extracting the
fractional numerator gives a positive series with scaled ratio bounded
by j+5+10/j. A new sine comparison allows the entire signed range,
and the extra ratio cost after j=20 is less than 121/100 in total.
Exact Python mobius_real_two.py exited 0 with 7,643 boxes of maximum
depth 21, two Bernstein polynomial checks, the exponential check and
1,104 rational coefficient controls. This combines with the trivalent,
middle and higher notes to cover all p≥2 under the valence constraint
for the complex Möbius family with real exponents. The proof is informal
with exact computational certificates. No new Lean certification.
The unrestricted Goodman problem remains open. Publication pending.
Next investigate extending the derivative comparison to more than
one pole.

### Sharp derivative prefix comparison (OpenAI Codex)

The bivalent real exponent proof was re-read and its Python certificate
passed again (7,643 leaves at depth 21, 1,104 coefficient checks). No
gap found. The real exponent results through p=2 were included in the
five-project GitHub checkpoint caaf203.

See derivative_prefix.md for a separate all-p result. For
zF″−(q−1+B)F′ of degree at most p−2, 1≤q≤p, B(0)=0, all Goodman
rows hold whenever each absolute coefficient prefix of B has sum at
most (2p+1)m+(m mod 2). This is saturated by Koebe to the pth power.
The proof uses the derivative envelope and summation by parts, with no
valence premise. It covers multi-pole derivatives, complex powers of
bounded total variation and arbitrary low-degree forcing terms.
Exact Python derivative_prefix.py exited 0 on 32,800 scalar profiles,
8,142 extreme prefixes and 4,400 derivative rows. Proof informal, no
Lean theorem. The prefix restriction excludes general critical behavior.
Next investigate controlling derivative zeros via a numerator term in
the recurrence. Pending publication.

### Critical points and a sharp derivative threshold (OpenAI Codex)

See derivative_hook.md. The Goodman rows for all primitives with
F′=(1+bz)P/V, deg P≤p−1, deg V≤2p+1, V zero-free in the open
disk and |b|≤r have a necessary and sufficient scalar test. The
optimal uniform r is 1/3. Arbitrary critical points via P are allowed.
The extremal test is a limiting row. A bivalent-parameter example
at r=3/4 passes the first row but fails at n=12 without a valence
assumption. No disproof of Goodman is implied. Exact Python passed
4,500 scalar checks and 5,400 direct transfers, proof informal only.
Next test which repeated-pole columns are actually p-valent, or
exploit numerator constraints from valence. Publication pending.

### Valence at a single boundary pole (OpenAI Codex)

See centroid.md. For genuine p-valent primitives with derivative
A(z)/(1−z)^(2p+1), deg A≤p, all Goodman rows follow with arbitrary
complex numerator. Equivalently this handles rational functions
R(z)/(1−z)^(2p) plus a constant with deg R≤p, after rotation.
Large target values force the centroid of the inverse polynomial
roots into Re w≤1/2, giving an exact sufficient coefficient budget.
The previous n=12 violation is excluded by this geometric test.
Informal proof, exact Python centroid.py passed 6,300 column checks
and 330 rational rows. The argument depends on the single boundary
pole. Next consider additional poles or increasing the numerator
degree by using the next term of the inverse-root expansion.
Publication pending.

## Sharp column comparison after 85f5ecc

GoldmanCentroid.lean certifies the exact gap and strict inequality
for k<p using the pinned Lean toolchain with warnings as errors.
The gap is (p−k)(n+p+k)/(p(n+k)). This isolates the last column as
the only possible equality column. The analytic argument and the
column transfer in centroid.md remain informal. Published through
85f5ecc, new Lean source pending GitHub write access.

### Product centroid extension (OpenAI Codex)

See centroid_product.md. For p-valent F with derivative
P Q/(1−z)^(2p+1), deg P≤p, Q=∏(1+b_i z) with nonnegative b_i,
all Goodman rows follow if ∑ b_i/(1+b_i)≤1/√8 or under the more
general endpoint test there. This allows unbounded degree, including
logarithmic primitives, by Rouché near the boundary pole and a
positive suffix decomposition. Informal proof with 10,920 exact
Python transfers passed. Complex additional factors may break
positivity. Next investigate complex phases or holomorphic factors
via absolute perturbation bounds. No Lean claim. Publication pending.

### Analytic centroid extension (OpenAI Codex)

See centroid_analytic.md. The perturbation Q may now have complex
coefficients and infinitely many terms when it extends across the
closed disk. With Q(0)=1, β the sum of absolute nonconstant
coefficients and u=Re(Q′(1)/Q(1)), it suffices that 2u≥β and
1/(1+2u)+3β≤2. A telescoping difference after eliminating the free
coefficient controls the output without suffix positivity. Informal
proof plus 2,160 exact Gaussian rational transfers passed. No Lean
claim. This still assumes one dominant pole with a restricted
perturbation. Next optimize the scalar endpoints or address
multiple boundary poles. Publication pending.

### A second pole without small coefficient mass (OpenAI Codex)

See centroid_second.md. A derivative with denominator
(1−z)^(2p+1)(1−cz), 0≤c<1, numerator P H with deg P≤p and
H=∏(1+b_i z), 0≤b_i<1, H(1)/H(−1)≤2, satisfies all Goodman
rows under p-valence. The argument uses a convex mixture of
truncated sums and sharper binomial ratios. Informal proof with
8,640 exact Python transfers and kernel checks passed. No Lean
claim. This treats aligned real poles and a second pole of order
one. Next explore the threshold for two exterior poles or phases.
Publication pending.

### Nonnegative hook coefficients (OpenAI Codex)

See centroid_hooks.md. In the previous derivative formula H need
only have nonnegative hook kernel coefficients, H and its reciprocal
analytic through the closed disk, H(0)=1 and H(1)/H(−1)≤2.
This admits arbitrarily many additional aligned poles, exponential
multipliers, and a cubic example with nonreal zeros. Convexity of
1/H(−v) gives a shorter scalar proof. Informal proof plus 5,040
exact Python rows passed. No Lean claim. Arbitrary pole locations
and unrestricted kernel signs remain open. Publication pending.

### Exact criterion for the centroid relaxation (OpenAI Codex)

See centroid_sharp.md. Fix a product Q of aligned nonnegative
linear factors and reciprocal factors, α=Q′(1)/Q(1). All rows
at all p under the centroid constraint alone hold iff
Q(1)≤1+2α and Q(1)/Q(−1)≤2(1+2α). Sufficiency applies to
actual p-valence, necessity only to the larger relaxation.
The key comparison orders kernel tails by nonnegative Toeplitz
minors and sums against decreasing Pascal differences. Informal
proof with 3,024 exact rows and two centroid-only leading
violations passed. No Lean claim. Next seek stronger constraints
from true valence where these tests fail. Publication pending.

### Sharp fixed-p test (OpenAI Codex)

See centroid_fixed.md. The all-row criterion for the centroid
relaxation reduces at each fixed p to the two leading columns
k=1,p. Exact coefficient tail ordering replaces a scalar majorant,
and discrete convexity forces endpoint maxima. Passing valences
form an initial segment. Q=(1−3z/5)^(-2) passes exactly through p=4.
This cutoff applies to the relaxation and implies sufficiency for
true valence where it passes. Informal proof and 12,240 exact Python
transfers checked. No Lean claim. Next isolate additional valence
constraints beyond the centroid. Publication pending.

### True-valence gain from the inverse cubic (OpenAI Codex)

See centroid_cubic.md. For p≥2 and Q=(1−cz)^(−2), all Goodman
rows for genuine p-valence extend strictly beyond the exact centroid
cutoff c_p, including c_4=3/5. The saturated first column has a
positive cubic derivative term after centering, giving two additional
inverse roots by Rouché. Compactness gives an existential ε_p>0
with validity through c_p+ε_p. Informal proof plus 649 exact
expansions checked. No explicit ε_p or Lean proof. Next quantify
the obstruction or extend it to general products. Publication pending.

### Explicit five-disk certificate (OpenAI Codex)

See centroid_disks.md. For p=4 and Q=(1−cz)^(−2), true valence
gives every Goodman row through c=0.6000001. The centroid cutoff
is exactly 0.6. A failing row forces the derivative into an explicit
coefficient neighborhood of the saturated column. Five rational
Rouché disks then contradict four-valence. Exact Python interval,
polynomial division and disk controls passed. Analytic proof informal,
no Lean claim. Next exploit output phase normalization or optimize
inverse targets to enlarge the certified interval. Publication pending.

### Adaptive five-disk certificate (OpenAI Codex)

See centroid_midpoint.md. The p=4 double-pole bound now reaches
c=0.601. The target is the even part of the scaled polynomial at i,
with the odd part determining a common shift of two disks. Keeping
the centroid moment separate gives control of that shift. The
exact rational Python interval replay passed. Analytic implication
informal, no Lean claim. Next adapt the interior and boundary
centers further or extend the method to other p. Publication pending.

### Uniform all-valence gain on bounded product families (OpenAI Codex)

See centroid_strip.md. For every finite A there is ε(A)>0
such that all rows hold for genuine p-valence simultaneously at
all p when Q is a finite product of aligned linear and reciprocal
factors, α=Q′(1)/Q(1)≤A and Q(1)/Q(−1)≤2(1+2α)+ε(A).
The number of factors is unrestricted. In particular the single
numerator and repeated double denominator thresholds both increase
strictly beyond (1+√8)/7 for genuine valence. A limiting centroid
failure would concentrate its inputs at k/p→0. Its transformed
derivative has positive cubic phase, forcing p+1 inverse points by
a logarithmic strip argument. The earlier X test is redundant.
Informal proof and 3,036 exact moment calculations passed. No
explicit uniform gain or Lean claim. Next investigate unbounded
α or effective phase estimates. Publication pending.

### Uniform multiplicative gain with unrestricted α (OpenAI Codex)

See centroid_escape.md. There exists a universal δ>0 such that
the genuine p-valent product class satisfies every Goodman row
whenever Z≤(2+δ)(1+2α). This holds across all valences and factor
counts, including α→∞. In that regime a single denominator pole
approaches the disk. A midpoint cancellation bound lets the strip
count use a first-order phase after changing normalization.
Informal proof with 9,504 exact algebraic checks passed. No explicit
δ or Lean claim. The full conjecture remains open. Next obtain
effective constants or remove further multiplier restrictions.
Publication pending.

### Poisson control of single large-valence columns (OpenAI Codex)

centroid_poisson.md proves informally that for any fixed zero-free
analytic multiplier Q on a neighborhood of the closed disk with
Re Q′(1)/Q(1)≥0, all sufficiently large p and single initial columns
k≤(1−η)p have strict Goodman slack uniformly over n>p. No bound on
the multiplier norm or product assumption. The slit-strip method
extends down to every radius R>1/4 by a saddle contour with an
exponentially small crossed residue. Boundary phase ordering from
valence then gives monotonicity by the Poisson kernel. Exact Python
passed 4,584 transfer controls. No Lean result. Next investigate
mixtures concentrated in narrow bands. Publication pending.

### Arbitrary finite clusters and exterior zeros (OpenAI Codex)

centroid_clusters.md proves strict Goodman rows for all sufficiently
large p with inputs concentrated in any fixed finite number of
sufficiently narrow bands below k/p=1. Arbitrary complex phases
and vanishing leakage to other indices are allowed. Count exterior
zeros in addition to the inverse points on the strip, remove
right-half-plane zeros and apply Poisson to the normalized quotient.
Partial fractions recover each input weight. Python passed 1,640
exact factorization checks. Analytic proof informal. Next pass to
arbitrary measures by matching reflected zeros. Publication pending.

### Full interior bands (OpenAI Codex)

centroid_band.md removes the finite cluster count entirely. For
any fixed interior band a≤k/p≤b with 0<a<b<1 and a fixed multiplier
Q as above, arbitrary complex inputs in the band with sufficiently
small leakage satisfy every Goodman row for all sufficiently large
p. A reflected formula permits atomic approximation with all
left-half-plane zeros fixed. Positive spectral factorization excludes
equality. Exact Python checked 2,978 reflected identities and 218
interlacing systems. The argument is informal and thresholds are
existential. Next investigate mass accumulating at zero, where
reflected zeros may also accumulate. Publication pending.

### Lower band edge and arbitrary concentration near zero (OpenAI Codex)

centroid_edge.md extends the large-valence theorem to arbitrary
distributions in 0≤k/p≤b for each b<1 with small leakage. A canonical
product allows left zeros accumulating at zero. The possible residue
at zero costs at most half its Goodman budget, and equality is excluded
by a reflected spectral factor. Exact Python passed 2,978 finite
product and residue checks. Analytic estimates informal only. Next
treat t=1 on the upper edge by projecting against output phase.
Publication pending.

### All rows for a fixed analytic multiplier at large valence (OpenAI Codex)

centroid_diagonal.md removes the upper cutoff using a projection on
the output phase and a strict first-order loss at the endpoint. For
any fixed Q zero-free and analytic on a neighborhood of the closed
disk with Re Q′(1)/Q(1)>0, every genuinely at most p-valent primitive
of P Q/(1−z)^(2p+1), deg P≤p, satisfies all Goodman rows at every
sufficiently large p. No initial coefficient or size restrictions.
The same holds for real part zero unless |Q| is constant on the
real diameter. Exact Python passed 5,240 finite checks, while the
full analytic proof and all compactness steps are informal. No Lean
claim or effective threshold. Next review edge estimates and seek
extensions beyond the restricted derivative class. Publication pending.

### Stieltjes obstruction and interior critical points (OpenAI Codex)

centroid_stieltjes.md removes the sign test on Q′(1)/Q(1) and
permits interior zeros with |z/(1−z)²|>1/4. For Q analytic near
the closed disk with Q(0)=1 and no circle zeros, large-valence
failures force no interior zeros and a positive Stieltjes mixture
representation for |Q| on the diameter. Every nonconstant polynomial
meeting these zero restrictions therefore satisfies the asymptotic
theorem. Exact Python passed 840 pole, 490 correction and 385
pushforward checks. Analytic proof informal. Next allow varying
polynomials and circle zeros. Publication pending.

### Fixed excess degree and arbitrary roots (OpenAI Codex)

centroid_excess.md treats every numerator of degree at most p+d for
fixed d, with denominator (1−z)^(2p+1) in the derivative. As p grows,
the normalized additive Goodman deficit has nonnegative liminf for
any sequence of rows. Near-failure forces aligned input concentrated
at k/p→1 and every positive excess coefficient tending to zero.
No root restrictions. This leaves small possible violations near
the last column. The argument is informal. Exact Python replay of
centroid_excess.py passed 2,175 meromorphic reflection systems and
1,700 free-coefficient transfers. No Lean certification. Next study
vanishing perturbations at the endpoint. Publication pending.

### Arbitrary fixed excess for real coefficients (OpenAI Codex)

centroid_one.md proves informally, assuming centroid_excess.md, that
for each fixed excess d all rows hold at all sufficiently large p
with real Taylor coefficients and no numerator root conditions.
The derivative denominator is (1−z)^(2p+1). An exact even comparison
saturates every column. A strip argument on the vanishing perturbation
scale leaves a signed coefficient beyond the allowed degree. Under
complex data with d=1 a quadratic imaginary tangent can still cancel
that coefficient. Exact Python passed 15,136 reciprocal rows, 2,475
scalar identities and 1,330 higher tails. No Lean verification.
Next test the finite-p phase shift for that tangent. Publication pending.

### Complex data with limited high phases (OpenAI Codex)

centroid_cone.md extends the real result to arbitrary complex inputs
when only the first floor((d+1)/2) excess coefficients are real
relative to the sum of the W inputs. More generally the imaginary
direction must concentrate in a low-dimensional subspace for failure.
At d=1 an explicit parabolic strip is necessary. Exact Python passed
10,416 coefficient and 1,086 tangent checks. The proof is informal.
Next examine the small complex perturbation inside this strip.
Publication pending.

### All complex data at one excess degree (OpenAI Codex)

centroid_shift.md now resolves the surviving imaginary tangent at
d=1. For all sufficiently large p the denominator (1−z)^(2p+1)
and arbitrary numerator degree at most p+1 in the derivative give
all Goodman rows under p-valence. The finite-p radial displacement
of the two boundary inverses leaves an explicit positive margin.
A remaining cubic coefficient then has fixed sign. Exact Python
passed 500 phase and margin systems and 19,434 row checks. Informal
proof only, with no effective threshold. Next test d=2, where the
next free coefficient may cancel a second-order term. Publication
pending.

### Two excess degrees with a final window (OpenAI Codex)

centroid_window.md handles d=2 with arbitrary complex coefficients
when the first p inputs are supported in k≥p−c√p for some c>0
and p sufficiently large. The quartic term in the phase equation
has fixed sign after the cosine cost is retained. Exact Python
passed 3,325 scalar cancellations and 2,080 tail checks. The analytic
proof is informal and thresholds existential. Next treat spread
outside the window by retaining nonlocal moment terms. Pending
publication.

### Signed obstruction at excess degree two (OpenAI Codex)

centroid_sign.md treats arbitrary complex coefficients without the
support restriction whenever h₁ h₂ ≥ −K h₁²/p for fixed K, with the
imaginary parts measured relative to the input sum. The corrected
mixed term in any hypothetical counterexample must instead approach
−m₃−h₁²m₁/2 to leading order. Exact Python passed 1,650 completed
sine squares and 2,475 tail coefficients. The analytic argument is
informal, with no effective threshold. Publication pending. Next
retain the fourth moment and the input-phase covariance.

### All fixed excess degrees on a single column (OpenAI Codex)

centroid_energy.md proves informally that one arbitrary nonzero
input among the first p coefficients suffices for every fixed
excess d and all large p with arbitrary complex numerator. The
geometric reciprocal column gives a bounded-degree rational modulus
comparison. The exact boundary energy transported by a disk
automorphism is a strict sum-of-squares improvement over the
finite-p correction. Python passed 15,147 transfers and 5,049
systems of energy, weight, and differential checks. No Lean proof
or effective threshold. Next treat multiple columns by controlling
the phase and variance errors relative to this energy. Publication
pending.

### Arbitrary complex inputs, every fixed excess degree (OpenAI Codex)

centroid_residues.md extends centroid_energy.md to all complex
inputs and all fixed d for sufficiently large p in the family
F′ = A/(1−z)^(2p+1), deg A ≤ p+d. The informal proof subtracts
the squared output budget from the squared transfer and divides
by the positive budget. All residues away from −1 are nonpositive,
including after the special correction for p−k≤d. Partial fractions
give a compact positive measure. Right-side poles can be removed
at a cost with favorable sign in every output row. The transported
boundary energy then gives the strict contradiction. Python checked
570 pole systems and 3,276 transfers. No effective threshold or
Lean certification. Re-audit the analytic argument and earlier
concentration dependencies. The unrestricted Goodman problem
remains open in this research. Publication pending.

### Quantitative gap and all extremizers (OpenAI Codex)

centroid_stability.md gives an informal stability consequence for
every fixed d at large p. The normalized deficit is at least c_d
times the capped rotation-invariant perturbation scale divided by
p. Equality at one Goodman row forces equality at every row. The
normalized extremizers are aligned reciprocal mixtures supported
on k≥p−d. Perturbing the pth power of a univalent function proves
optimality of the factor 1/p for d≥2. Python passed 464 reciprocal
columns and 398 sharpness computations. No formal verification or
effective threshold. Next consider the order at d=1 and varying
denominators. Publication pending.

### Sharp order also at excess one (OpenAI Codex)

centroid_winding.md gives perturbations at d=1 with the same
1/p order relative to the capped tangent scale. A reciprocal
lower-column term removes the excess quadratic coefficient.
Strict convexity of the log radius and the order of the two
equal-radius phases give p-valence by boundary winding. Exact
Python passed 397 deficit calculations and 3,100 phase identities.
Informal proof only. Next consider varying denominators and
finite-p winding tests. Publication pending.

### Additional exterior poles (OpenAI Codex)

centroid_exterior.md extends the informal large-p fixed-excess
gap and classification to derivative denominators with h extra
factors 1−c_i z, uniformly for 0≤c_i≤c_*<1 and fixed h. The
positive convolution of binomial tails and the signs of residues
survive. Python passed 4,860 denominator systems and 400 residue
checks. Complex pole locations remain outside this proof, since
rational functions of constant modulus on the real diameter can
have conjugate pole-zero pairs. No formal verification. Publication
pending.

### Arbitrary complex poles away from the negative ray (OpenAI Codex)

centroid_phase.md extends the informal all-row fixed-excess
argument to a fixed number of extra poles with reciprocals in
a compact subset of the punctured disk excluding the negative
real interval. Nonconstant rational limits of unit modulus on the
real diameter are now ruled out by applying the boundary energy
at finite phase before taking a small perturbation scale.
Python passed 3,768 complex-phase and signed-tail systems.
No formal verification or effective threshold. Negative real poles
can meet the reciprocal columns directly, so the current
concentration proof does not cover them. Publication pending.

### Finite-p boundary root criterion (OpenAI Codex)

root_winding.md handles arbitrary analytic order-p inputs when
modulus sublevels on an exhaustion are connected. The pth root
is univalent by orbit counting, giving every Goodman row by
Bieberbach convolution. A failure in this case needs an interval
of radii with opposing phase increments on separate boundary
arcs. Includes an explicit weighted Taylor criterion around
Koebe powers. Python checked 8,125 phase systems and 1,390
coefficient rows. Informal proof. No unrestricted conclusion
or Lean verification. Publication pending.

### Polynomial uniformization from two extrema (OpenAI Codex)

strip_lift.md removes the order-p assumption for a partial
conclusion. Two simple boundary modulus extrema on an exhaustion
about possibly moving centers give a polynomial lift of degree at
most p. Attach the missing angular intervals and power caps and
uniformize the resulting sphere. Thus previous polynomial-lift
Goodman rows apply, including the first two for every p. Python
passed 80,080 sheet counts and 272 ramification ledgers.
Uniformization is informal. Next consider more than two extrema
and possible topological obstructions. Publication pending.

### Disjoint-arc polynomial-lift criterion (OpenAI Codex)

branch_lift.md replaces the two-extrema assumption by a budget
test on the full tree of boundary sublevel arcs. Each branch needs
enough angular turns for positive width. The maximum cost over
disjoint arc families is exactly the minimum total for this
construction. The resulting strip gluings and power caps give a
sphere, hence a polynomial model and the earlier partial Goodman
rows. Python passed 287,013 small-tree allocations and 5,150
topology counts. Informal argument, with no formal verification.
Publication pending.

### Sharp curvature threshold (OpenAI Codex)

curvature_lift.md gives a finite-p model criterion with no prior
valence assumption. Total absolute boundary curvature below
2π(p+1) on an exhaustion gives a projection with at most p maxima,
then a lift of degree at most p and the known polynomial-lift
Goodman rows. The strict threshold is sharp for the model even
under p-valence by z+a z^(p+1) and a Newton-sum obstruction.
Python passed 2,940 crossing systems and 1,791 obstruction checks.
Informal proof. Equality of curvature alone does not imply a
Goodman violation. Publication pending.

### Projection hook bound for every row (OpenAI Codex)

projection_hook.md now gives all Goodman rows when some projection
has at most 2p angular derivative sign changes on each of an
exhausting sequence of circles. Multiply the projected derivative
by the sign-change polynomial to form a positive measure. Division
without the constant quotient term yields hook coefficients and
exactly the required paired budgets. In particular all rows now
follow under the curvature criterion, independently of the model.
Python passed 2,320 Gaussian integer division checks and 40,260
paired budgets. The proof is informal. Next bound the cost of
additional boundary oscillations. Publication pending.

### Uniform allowance for extra projection oscillations (OpenAI Codex)

projection_error.md replaces the sign-change cap by an approximate
sign test. A negative mass of up to δB/9 is admissible where δ
is the node dispersion and B the first-p Fourier budget. The
estimate combines a simplex expectation for complete homogeneous
polynomials with a subset swap for elementary polynomials. Python
passed 1,035 Gaussian node systems and 5,050 finite margins. This
is informal and does not show that every p-valent function meets
the test. Publication pending.

### Quarter-dispersion allowance (OpenAI Codex)

projection_pairs.md improves the negative-mass budget from δB/9
to δB/4 uniformly for every row. Sample a subset through two or
four disjoint pairs and strengthen the simplex moment for the
higher rows. The termwise first-row bound is tight for a four-node
example. Python passed 1,035 Gaussian node systems and 5,050
budget checks. Informal deduction, no Lean result. Next optimize
the nodes against an arbitrary fixed projection and investigate
how much of the boundary criterion follows from valence.
Publication pending.

### An L¹ primitive transport criterion (OpenAI Codex)

projection_transport.md bounds every normalized quotient derivative
by 2/Δ, uniformly in p and n, using two nodes at distance Δ.
It suffices to approximate the weighted primitive in L¹ by a
monotone lift with the same increment, within δΔB/4. This covers
even non-BV boundary data as a sparse-series example shows. Python
passed 17,187 diameter comparisons, 1,800 quotient budgets and 40
sparse checks. No general consequence from valence or formal
certification yet. Next exploit arbitrary polynomial factors and
signed winding data. Publication pending.

### Second row for every analytic saturated zero (OpenAI Codex)

saturated_second.md proves informally that ord₀F=p≥2 and at most
p-valence imply |C_{p+2}|≤p(2p+1)|C_p|, with equality precisely
for Koebe powers up to rotations and scaling. No restriction on
the first logarithmic coefficient or the Taylor tail. Rouché on
radius 16/25 gives |H|²≤9/2 for the normalized inverse root,
and comparison of two radial deficits plus weighted Bergman
contraction controls the real second variation. Python passed
10,000 charges and 12,600 column checks. The analytic theorem
has not been checked in Lean. Next compare three weighted deficits
for the third row. Publication pending.

### Every saturated input through a linear window (OpenAI Codex)

saturated_window.md proves informally the sharp saturated Goodman
rows through 39(j−1)≤2p−1, n=p+j, for arbitrary analytic F with
ord₀F=p≥2, no next-coefficient restriction. Compare every integer
radial deficit to the first, invert the linearization by the
substitution z=u/(1+u)², then control the phases in successive
normalized coefficient ratios. Python passed 1,830 inverse and
linearization tests, 11,852 coefficient ratios and the rational
constant bounds. No Lean certification. Next try direct inversion
of the radial kernel and improve the window. Publication pending.

### Sharp saturated third row down to p=5 (OpenAI Codex)

saturated_third.md combines the second and third radial deficits
to eliminate the real cubic variation. A sharpened second charge
and exact polynomial positivity now cover p≥5, improving the
window's p≥40 for this row. Python passed 15 shifted coefficients
and 8,379 loss identities. Informal analytic theorem. The smaller
p require a stronger joint area estimate. Publication pending.

### Valence-four third row (OpenAI Codex)

saturated_four.md improves the sharp saturated third row to p=4,
using a coupled second and third radial deficit and a common
weighted Bergman estimate on the two remainder tails. Python
confirmed all 60 rational intervals including polynomial checks
for the infinitely many higher coefficients. Informal proof.
Remaining third-row valences are 2 and 3. Next combine the
lower-order tail terms before applying separate square bounds.
Publication pending.

### Uniform sharp third saturated coefficient (OpenAI Codex)

saturated_cross.md completes the cases p=2 and p=3 and gives an
informal proof for all p≥2. Pair the exact derivative tails before
bounding them. Their mixed product has a uniform pointwise square
completion and the remaining convolution costs at most δ²/30.
saturated_cross.py passed 14 coefficients per small valence and
84 uniform coefficients by exact Python. No formal verification.
Next investigate higher rows using paired tail products.
Publication pending after 85f5ecc.

### Fourth saturated row down to valence six (OpenAI Codex)

saturated_quartic.md proves informally the sharp n=p+4 row
for p≥6, down from p≥59, with the same Koebe equality family.
Transfer the fourth tail to the third derivative and optimize
the resulting two-tail quadratic pointwise before integration.
Exact Python passed 166 polynomial coefficients and 4,950 loss
identities. No Lean verification. Next tighten the fourth tail
transfer at small valence. Publication pending.

### Fourth saturated row at p=5 (OpenAI Codex)

saturated_five.md gives the sharp bound 715 at valence five via
frequency-dependent transfer of the fourth tail and joint low
coefficients. Python passed 40 polynomial coefficients and every
frequency comparison. Analytic proof informal. Next improve the
low-frequency derivative coupling at p=4. Publication pending.

### Valence four, row eight (OpenAI Codex)

saturated_eight.md gives the sharp bound 330 and equality case
for F=z⁴+O(z⁵) at most four-valent. Keep the degree-three upper
weight surplus and exact fourth and fifth cubic tail entries.
A four-variable Hermitian form passes via all leading minors.
Exact Python 114 rational coefficients. Informal proof. Remaining
saturated fourth-row valences are 2 and 3. Publication pending.

### Seventh coefficient at valence three (OpenAI Codex)

saturated_seven.md proves informally the sharp 126 when x≤.85
or 1−x≤1/3600. Frequency-dependent Young transfer at multiplier
three and a matching of the cubic linear tails yield nine exact
positive definite 10×10 matrix checks and 21 scalar coefficients.
Python passed, no Lean. The intermediate band needs a better
nonlinear bound. Constant Young transfer alone lost too much at
small deficit. Next retain nonlinear mixed products. Publication pending.

### Sharp seventh coefficient for valence three (OpenAI Codex)

saturated_lift.md closes the entire intermediate band in the
preceding partial result. For at most three-valent F=z³+O(z⁴),
the sharp bound is 126 with equality just for Koebe cubes.
Keep pair products in the transfer, add two nonpositive area
terms, then allow the symmetric pairs to vary independently.
Exact Python passed 33 rational 80×80 positive definite matrices,
63 scalar coefficients and tail constants. Analysis informal,
no Lean. Together this yields the saturated fourth row at p≥3.
Remaining p=2 has a smaller multiplier margin. Next study that
obstruction or higher saturated rows. Publication pending.

### Signed saturated window (OpenAI Codex)

saturated_signed.md lowers the linear-window factor from 39 to 18.
Thus 18(j−1)≤2p−1 suffices for the sharp saturated row p+j,
with equality only at Koebe powers. Retain alternating moment signs
after inversion and absorb the third and fourth real terms together.
Exact Python rational bounds passed with squared-ratio margin
above .0176 times the first deficit. Informal proof. At p=2 the
quartic transfer from the preceding valence-three argument fails
at the radial multiplier endpoint, so this route instead improves
the general window. Next sharpen intermediate moments by comparing
their high tails. GitHub publication pending.

OpenAI Codex. saturated_pair.md improves the sharp general saturated
window to 15(j−1)≤2p−1. Derivative tails transfer consecutive signed
moments, and convolution of inverse columns absorbs the unfavorable
sign. Exact Python saturated_pair.py passes with margin above .0296.
Analytic proof informal, no Lean. Replacing individual moment prices
without transferring signs was too costly. Next couple the second
and third moments directly to improve the low-order loss.
GitHub confirmed through b9a7b71, this extension pending.

OpenAI Codex. saturated_frequency.md improves the second area loss
to 19/2 using 39 frequency-dependent Young weights and the saturated
window to 14(j−1)≤2p−1. Python rational verification passed with
margin above .0403, and saturated_pair.py still passes. Informal
analysis only. Next use low-frequency residuals more effectively in
the fourth signed inversion. GitHub publication pending.

OpenAI Codex. saturated_fourth_transfer.md reaches 13(j−1)≤2p−1
for saturated functions using a signed fourth-to-third transfer
and Cauchy estimates on both direct and ratio recurrences. Rational
Python verification passed with .04113 margin. No Lean. The
high-moment series grows rapidly at the next threshold, so the
next step is to extend paired bounds beyond degree eight.
Remote publication pending.

OpenAI Codex. saturated_radius.md proves the saturated window
12(j−1)≤2p−1 informally. A quadratic sign assumption improves
the support radius only until it contradicts the corresponding
second loss, giving a universal bound Y>−1.77δ near equality.
The transfer pairs now run through degree 16. Exact Python checks
passed with margin above .029, including all three preceding
replays. No Lean update. Next exploit a phase-sensitive derivative
tail or cancellation in the fourth transfer. Publication pending.

OpenAI Codex. saturated_lower.md improves the sharp saturated range
to 11(j−1)≤2p−1. Cauchy comparison forces a positive third radial
moment when the second loss is large. Whole-column inversion avoids
spending that gain on each higher coefficient separately. Exact
rational Python passed 38 high-loss intervals and the low-loss case,
margin above .0234. Informal proof only. Next tighten paired moment
prices and phase losses. Publication pending.

OpenAI Codex. saturated_split.md obtains the saturated threshold
10(j−1)≤2p−1 by using a direct Cauchy remainder until r=.9999
and the moment argument only beyond that point. The third
coefficient has favorable real sign when the adverse second
term is largest. Exact Python margins above .036 and .0178 for
the two ratio regions. No Lean. Next retain the signs of the
combined nonlinear pairing charges. Publication pending.

OpenAI Codex. saturated_kernel.md advances the sharp saturated
window to 9(j−1)≤2p−1 by Abel summation into a single signed
area polynomial. This keeps the cancellations in the quadratic
derivative and nonlinear pairing terms. Exact Python checked
twelve initial kernels, the infinite tail bound and both radial
ranges. Margins above .04 and .068 respectively. Informal proof,
no Lean promotion. Next optimize the direct intermediate range
and use radial Hessian bounds for a wider kernel domain. Remote
publication pending after b9a7b71.

OpenAI Codex. saturated_eighth_window.md widens the saturated
range to 8(j−1)≤2p−1. Five separate direct intervals and the
third-coefficient sign pay for the stage up to .9998. Abel
summation now checks thirteen kernels and 84 low rows apiece.
The Python replays passed exactly at factors eight and nine.
Informal proof, no Lean promotion. Next improve the Real part
bound directly in the transition band. Publication pending.

OpenAI Codex. saturated_seventh_window.md obtains the sharp
saturated range 7(j−1)≤2p−1. A partial Hardy saving and the
degree-three Young slack improve the second loss at moderate
deficit. Radial Hessians lower the signed kernel remainder near
equality. Exact Python passed 35 intervals and 15 kernels, with
squared-ratio margins above .009 and .021. Both previous kernel
checks also passed. No Lean update. Next retain low derivative
energy in the leading multiplier charge. Publication pending.

OpenAI Codex. saturated_mean.md reaches 5(j−1)≤2p−1 via Jensen
on the leading recurrence coefficient followed by AM–GM on all
squared ratios. A regrouped high-row matrix estimate avoids
large individual-monomial charges. Exact saturated_mean.py passed
15 intervals and 22 kernels with margins above .097 and .225.
Informal proof with the Koebe equality family, no Lean update.
Next retain the second power in averaging the cubic and phase
costs. GitHub publication pending.

OpenAI Codex. saturated_average.md reaches 4(j−1)≤2p−1 through
three recurrence-weight averages and a sharper modulus bootstrap.
Exact Python 179 finite averaging tests, 63 radial intervals and
30 signed kernels passed. Squared-mean margins exceed .0056 and
.125. Earlier factor-five replay also passed. No Lean update.
Next exploit the exact negative cubic term at larger ratios.
Remote publication pending.

OpenAI Codex. saturated_half.md improves the sharp saturated
coefficient window to 7(j−1)≤2(2p−1). Signed modulus induction,
the degree-four Abel mass and the smaller disk norm of the
squared remainder are essential to these estimates. Exact Python
checks passed for 110 finite averaging tests, 254 radial sign
cases and 37 kernels through order 40. Squared-mean margins
exceed .0041 and .036. Analytic proof informal, no Lean update.
Next retain the energy already charged to the second term in
the moderate-deficit phase bound. Remote publication pending.

OpenAI Codex. saturated_telescope.md widens the sharp saturated
window to 3(j−1)≤2p−1. The recurrence columns telescope exactly.
Replacing whole complex denominator products before averaging
allows geometric Abel kernels. Order four alone overspends, but
its mass is at most twice the third mass. Exact Python passed
9,384 column tests, 170 sign cases and 41 geometric kernels,
with squared margins above .0022 and .0043. The original radial
checker passed again with its default weights. Informal analytic
proof, no Lean promotion. Next improve the matrix estimate by
charging the degree-two diagonal using the small real part, and
use finer kernel masses beyond factor three. Publication pending.

OpenAI Codex. saturated_prefix.md advances to 23(j−1)≤8(2p−1).
The extra Hardy prefix savings bound the diagonal of degree two
in the geometric kernels. A uniform price at order four still
fails, so enclose all seven leading Abel masses together. Exact
Python passed 150 sign cases, 45 kernels and 574 rational mass
boxes (the latter rerun with an explicit rational type check).
Squared margins above .0043 and .0056. Analytic proof informal,
no Lean promotion. Next retain more Hardy prefixes or derive
a noncentral area inequality for displaced zeros. Publication pending.

OpenAI Codex. tilted_zero.md gives a new informal first-row result
outside the saturated class. For a zero of order p−1 and a further
zero of modulus 0<a≤10⁻⁶/p, the p+1 row holds sharply. Equality
comes from (1−a)² K^p−a K^(p−1) with the Koebe map K. Choosing a
radial weight via the inverse of its boundary modulus cancels all
unwanted linear coefficients. Harmonic trace estimates bound the
remaining error. Exact tilted_zero.py passed the scalar budget,
with no Lean promotion. Next seek a calibration at further rows
or for more displaced zeros. Publication pending.

OpenAI Codex. tilted_cluster.md extends the p+1 row to arbitrary
p-zero clusters including zero inside radius 10^(−40p)/2. No
slope restriction. A backward Fourier solve matches the linearized
coefficient defect, and the lower coefficients absorb the odd
modes of the zero product. The tiny radius buys uniform control.
Exact tilted_cluster.py checked scalar budgets and 858 binomial
identities, plus Fourier columns through p=40. Analytic proof
informal, no Lean promotion. The original saturated_mean.py and
saturated_telescope.py compatibility replays also passed. Next
calibrate higher rows using their geometric kernels. Publication
pending.

OpenAI Codex. tilted_window.md extends the sharp 23(j−1)≤8(2p−1)
window to arbitrary sufficiently small clusters of p zeros containing
zero, radius existential for fixed p. Exact telescoped weights
equal the first variation. The proof uses calibrated radial weights
and separates the nonlinear remainder from area integrals, since the
perturbed factor alone need not have saturated area signs. Exact
tilted_window.py passed 2,032 interpolation cases, low-order bounds
and 574 mass boxes. Analytic compactness and coercivity informal,
no Lean promotion. Next quantify the cluster radius or extend the
coercivity range. Publication pending.

OpenAI Codex. tilted_laplacian.md gives an informal local theorem
for every p≥2 and every fixed row, in a locally uniform neighborhood
of K^p. The radial derivative has a positive sine expansion by
discrete convexity. The imaginary Hessian is the sum of a block-count
covariance and a form controlled by a graph Laplacian. This removes
the local row cutoff and yields a general transfer from any sharp
saturated row with unique equality family to nearby zero clusters.
Exact tilted_laplacian.py passed 166 composition moments and 2,856
Hessian entries. No Lean promotion. Global control away from the
Koebe family remains open. Publication pending.

### Strict rearranged growth

OpenAI Codex. star_growth.md proves an informal uniform growth
deficit $r(1-s)/49152$ for the logarithm of the saturated root,
plus real logarithmic coefficient defects bounded by $2n^2(1-s)$.
The argument uses angular rearrangement and an integrated flux
test, followed by harmonic propagation. Exact star_growth.py
passed the three rational constants. Audited the tilted_laplacian
identities and reran all 166 composition and 2,856 Hessian tests.
No new Lean claim. Next use the growth deficit at the coefficient
saddle, where an uncorrected absolute integral loses strictness
for very small deficits. Publication pending.

### Every fixed linear range for large valence

OpenAI Codex. star_saddle.md gives an informal saturated theorem
for every fixed finite C, all p sufficiently large depending on C,
and every 1≤m≤Cp. Equality only for rotated Koebe powers. The exact
moving-saddle prefactor is holomorphic and conjugation symmetric,
so its log modulus costs O(1−s), dominated by the strict radial
gap of order m(1−s). This avoids a nonuniform asymptotic error at
Koebe. The local result also transfers this range to sufficiently
small p-zero clusters. Exact star_saddle.py passed 2,400
normalizations and 14 fixed-row polynomial tests. No Lean promotion.
Next seek explicit bounds and superlinear ranges by scaling the
implicit-function estimates in 1−v. Remote publication pending.

### All saturated rows at sufficiently large valence

OpenAI Codex. star_all.md removes the restriction on m/p in the
preceding informal theorem. For all p above an unspecified absolute
threshold, every saturated Goodman row holds with strictness outside
Koebe powers. Positive harmonic centered-arc deficits control the
angular shape relative to the actual saddle height deficit. A fixed
64th integral moment excludes remote peaks without estimates that
deteriorate with m/p. Exact star_all.py passed 4,257 kernel orders
and 180 scaling tests. The argument needs independent analytic
audit. No Lean promotion. Small p and general nonsaturated functions
remain open. Next seek a finite threshold or all-row fixed-p tests
using the positive kernel representation. Publication pending.

### Annular coefficient comparison

OpenAI Codex. star_annulus.md extends the saddle-height comparison
to Laurent perturbations on a small fixed annulus. Positive inner
and outer harmonic boundary data control the centered derivative
kernel, including the otherwise adverse reflected terms. Exact
star_annulus.py passed 225 Laurent inversions and rational correction
bounds. Analytic claim informal, no Lean promotion. Next match the
bottom arc comparison by a calibrated mean-zero reference for
nonsaturated zero clusters. Remote publication pending.

### A uniform zero-cluster radius for every row

OpenAI Codex. star_clusters.md extends the saturated large-p result
to all p zeros sufficiently close to zero including arbitrary
multiplicities and angular arrangements, assuming F(0)=0. One
existential radius for each sufficiently large p works across every
m. A mean-normalized symmetric Laurent reference and a linear tilt
absorb the nonsymmetric error using sign slack. Exact
star_clusters.py checked 3,248 Laurent identities and 2,080
Fourier equations. Analytic argument informal and pending audit,
no Lean certification. Both radius and valence threshold remain
ineffective. Next reduce reliance on clustering or on large p.
Publication pending.

### A comparison independent of extra root locations

OpenAI Codex. star_outer.md bounds the outer logarithm with model
−2p log(1−z)+2d log(1+z) at vanishing order p−d. For large p it
reduces every order p−1 failure to a single additional zero of
modulus below 100/p. Exact star_outer.py verified 4,864 coefficient
tests and 2,079 Blaschke comparisons. Informal argument, no Lean.
Next make the near-zero calibration uniform on that scale.
Publication pending.

### One missing order, every row, no root restriction

OpenAI Codex. star_one.md gives an informal theorem for every
Goodman row at all sufficiently large p when the order at zero
is at least p−1. The outer reduction confines a possible extra
root to 100/p. The bounded rows have a signed derivative independent
of the scaled root. Diverging rows use either the annular estimate
or cancellation after subtracting the phase at the small saddle.
Exact star_one.py passed 1,280 coefficient, 76,800 determinant
and 960 derivative checks. Analytic proof awaits independent audit.
No effective threshold or Lean promotion. Next examine order p−2
and the interaction between its first two rescaled root moments.
GitHub publication pending.

### Every fixed defect at zero

OpenAI Codex. star_defect.md extends the proposed all-row large
valence theorem to vanishing order ≥p−d for each fixed d. Normalize
the Blaschke factors by 1+2p|α|. Limiting triangular interpolation
rules out missing roots and unbounded scaled roots. Its derivative
is exactly m times the constant Laurent mode. A phase-sensitive
slack estimate then pays for the imaginary root modes uniformly.
Exact star_defect.py passed 890 symmetric interpolation identities
and 3,200 limiting identities with derivative checks. The proof
is informal, no effective p₀(d) or Lean claim. Next seek a growing
defect range using weighted sequence norms. Publication pending.

### Logarithmic defect at zero

OpenAI Codex. star_log.md extends the previous informal proof to
a defect c log p for an unspecified absolute c>0 and all rows
at sufficiently large valence. The scale d in the preliminary
root product and a factorial norm for triangular inversion give
only exponential losses in d. Split at m=p^(1/10). Exact
star_log.py verified 3,320 triangular checks, 19,920 row ratios
and 123 mode caps. The asymptotic theorem needs independent
analytic audit, including the earlier annulus and growth inputs.
No Lean promotion. Next eliminate exponential norm losses via
direct interpolation in the coefficients at zero. Publication pending.

OpenAI Codex. star_power.md stops at phase control (5), so the
power-range claim remains incomplete. star_power_small.md supplies
an informal small-row argument through m≤p^(1/10), differentiating
at fixed q and accounting for conjugation of positive Laurent modes.
The old star_power.py replay passed 15600 derivative checks and
2145 flux tests, including signed interpolation checks. These do
not certify the asymptotics. No Lean promotion. Next use the small
difference exponential exp(A*−A) on q for large rows after first
obtaining η≤K/m by the saddle estimates. Last remote d4f1009.

OpenAI Codex. star_transport.md derives sharp triangular operator
norms in both factorial and comparison row weights. Recovered
star_power_large.py and extended exact tests to the weighted
norm. Passed 148 columns at three weights and 402 ratio pairs.
Large-row tail remains open. Informal proof. Remote d61b015.

OpenAI Codex. star_absorb.md reduces large-row comparison to a
one-sided saddle loss with no exponential factor in d. Conditional
on the earlier analytic hypotheses. Exact star_absorb.py checked
152 signed columns and 1200 scalar cases. Next audit the saddle
loss uniformly when v tends to zero slowly. No Lean change.
Last verified remote e309790.

OpenAI Codex. star_vanish.md derives the conditional saddle loss
for large rows with v tending to zero, keeping absolute constants
on v²h. Exact star_vanish.py passed 432 Fourier kernel cases.
SaddleLoss.lean checked imagShift and absorb in pinned Lean
4.37.0-rc1 with cached Mathlib, warnings fatal and standard axioms
only. Analytic argument informal. Next fixed positive radius.
Last verified remote bf0cc33.

star_fixed_radius.md excludes positive limiting saddle radii
conditional on the annular comparison and star_power inputs.
FixedRadius.lean passed warnings-fatal with standard axioms
for scalar absorption only. Next audit analytic uniformity and
small rows. Last confirmed remote 158a531.

star_budget.md and star_budget_end.md propose the explicit
exponent 1/1000 in the high-vanishing-order result under the
uniform analytic inputs. star_budget.py checks selected power
balances exactly, with slowest listed saving 87/1000. Neither
the uniform analytic hypotheses nor the full comparison are
Lean certified. Next audit the angular energy assumptions.
Last confirmed remote 52038ce.

OpenAI Codex. star_uniform_energy.md supplies the local energy
input to star_budget_end uniformly in growing defect, improving
the error in the area estimate to C(κE+θ√E)/p. The slope and
real modes then cost θ²/p² in place of θ². Informal analytic
proof. Exact star_uniform_energy.py passed 17136 monomial
trace cases and 860 variations through order 40. No Lean change.
Next track the gain through the annular comparison. Remote
publication coordinated separately.

OpenAI Codex. star_even_log.md uses the even part of log B on
the annulus, obtaining positive-radius reference price
Cθ²((1−v)²+1/p) instead of Cpθ². Informal conditional proof.
star_even_log.py passed 358 Laurent and moment checks exactly.
No Lean changes. Next optimize the admissible defect exponent.
Publication coordinated separately.

OpenAI Codex. star_sqrt_local.md and star_sqrt_end.md propose
a square-root defect theorem, order at least p−c√p for some
absolute c>0 and sufficiently large p in every row, conditional
on the cited analytic comparisons. New ingredients retain m
in the differentiated kernel and divide only large factors
out of the localization polynomial. Exact star_sqrt.py checks
601 derivative and 2340 weight cases. No Lean promotion or
effective threshold. Next audit the localization and terminal
bounds independently. Last observed remote checkpoint 9bd634d.

OpenAI Codex. missing_hook.md proves all Goodman rows informally
for rational f with numerator degree ≤p−1, denominator degree
≤2p and vanishing order ≥⌈p/3⌉, without a valence condition.
The zero numerator coefficient allows one common correction
to the hook transfer. Exact missing_hook.py passed 4978 monomial
and 8417 weight checks. No Lean promotion. Next improve the
order requirement through support concentration. Remote da87044.

OpenAI Codex. hook_covariance.md removes the vanishing order
restriction completely for rational f(0)=0 with degrees ≤(p−1,2p).
An exact covariance of the hook gives two bounds, by random
disjoint pairs and simplex averaging, covering all rows without
valence. Informal proof. hook_covariance.py passed 120 hook
identities and 44096 scalar checks plus matching norm tests. No
Lean promotion. Next quantify how much leading numerator term
is allowed. Last independently observed remote 5c686b8.

OpenAI Codex. hook_tail.md extends the transfer to analytic
numerators with an absolute tail budget. Keeping the product
loss in both covariance bounds yields the exact limiting
allowance (k+1)/(p+1) for 2≤k<p with this correction, and
1/p for k=1. The centered four-variable case needs a separate
variance identity. Exact hook_tail.py checks eight symbolic
polynomials with 421 positive coefficients and 3500 weight
comparisons. General argument informal. No implication from
valence to the tail criterion has been proved. Next seek a
sharp first-column allowance. Last observed remote 019a224.

OpenAI Codex. hook_first.md raises the allowed first-column
weight to b/(p+1) with b≥7/4 for p≥3. Two small cases need
a strict pairing estimate and a centered cubic variance bound.
Exact hook_first.py checked four expansions, twelve short cases
and 1767 scalar identities. The analytic proof is informal.
Next approach the b=2 column limit via phase cancellation.
Last observed remote 3d902ca.

OpenAI Codex. hook_optimal.md proves the sharp analytic
numerator criterion informally for all p. Sharing the same
simplex moment with every tail coefficient gives the first
column allowance 2/(p+1). Every allowance (k+1)/(p+1) and
the tail penalty 2p/(p+1) is individually optimal for p≥2
by aligned-pole examples. hook_optimal.py passed 6 symbolic
polynomials, 3 short cases, 267 direct bounds, 3380 ratios
and 459 rational examples violating a relaxed criterion.
No valence claim on the examples or Lean certification of
the criterion. Next seek a route from analytic valence to
numerator control. Last observed remote 0d22250.

OpenAI Codex. HookMatching.lean passed targeted Lean 4.37.0-rc1
with -DwarningAsError=true against existing compiled dependencies.
The contraction identity, squared norm induction and marked sum
bound use only propext, Classical.choice and Quot.sound. This
formalizes the scalar matching lemma of hook_covariance.md,
leaving the complex analytic argument and enumeration outside
Lean. Last observed remote 45ae1af.

OpenAI Codex. hook_valent.md applies the optimal criterion to
an exactly p-valent analytic family g^p+a g^k for p≥10 and
p/3≤k≤2p/3. The univalent g is a Koebe perturbation with a
positive analytic tail under a derivative budget. A complex
annulus of a is allowed. Strict all-row bounds are informal.
hook_valent.py passed six general polynomial comparisons,
twelve small degrees and 919 additional exact tests. Next
allow complex perturbation tails. Last observed remote 1de9e9f.

OpenAI Codex. hook_complex.md removes coefficient positivity
and the absolute derivative sum restriction in hook_valent.md.
An arbitrary complex D with a uniform derivative bound suffices
by Parseval and weighted convolution of a truncated coefficient
sum. Exact hook_complex.py passed six polynomial checks, 27
small cases and 1733 ratios. General proof informal. Next
allow intermediate powers in the outer polynomial. Last
observed remote 7b02c08.

OpenAI Codex. hook_outer.md allows all intermediate powers
between g^k and g^p in the exactly p-valent family via s−1
independent complex factors with explicit caps and a nonempty
annulus for a. Informal strict all-row theorem. hook_outer.py
passed 147 direct degree cases and six positive expansions.
Next seek a denominator-independent condition on the inner
univalent map. Last observed remote 7e9bcc0.

OpenAI Codex. separated_powers.md gives all Goodman rows for
a g^k+b h^p with unrestricted complex amplitudes and arbitrary
normalized univalent g,h, whenever the stated binomial gap test
passes. In particular p−k≥sqrt(2p log(p+1)) suffices. For h=g
this includes polynomial compositions of valence at most p.
The proof uses the univalent coefficient theorem and is informal.
separated_powers.py passed 43420 rational row checks and eight
finite range tests. Next arbitrary lower polynomial terms via
the inverse theorem. Last observed remote 7e9bcc0.

OpenAI Codex. separated_poly.md extends separated powers to
arbitrary P(g)+b h^p by inverting the lower polynomial through
the univalent map g. The elementary sufficient degree range
reaches p/3−O(log p), and q=331 works at p=1000. Exact
separated_poly.py checked 57155 column and 14360 degree cases
plus eleven cutoffs. Informal proof using the inverse coefficient
bound. Next exploit the unused intermediate coefficients. Last
confirmed remote 55d5d7c.
OpenAI Codex. separated_filter.md uses vanishing intermediate
inverse coefficients and a contour filter to reach deg P≤3p/8
for p≥896 in P(g)+b h^p with P(0)=0. Informal theorem, all
Goodman rows, using the exterior area and univalent coefficient
theorems. The preliminary scalar bound failed at 2048. Retaining
j in the cost and summing a geometric progression resolves this.
Exact separated_filter.py passed rational constants, 11125
columns, 7450 cost bounds and 7447 convolution identities. Next
vary the filter degree and exploit the relation between the
second and third coefficients. Last confirmed remote 520a687.

OpenAI Codex. separated_cubic.md reaches deg P≤2p/5 at p≥3550
for all Goodman rows of P(g)+b h^p, using cubic filters on
two circles and Parseval for the inverse. The initial filter
list missed seven intervals. Adding two cubics fixed these.
Exact separated_cubic.py passed 100 cells, ten filters and
364 Bernstein leaves. Informal analysis only. Next adapt the
weight of the inverse coefficients to the lower cost and
optimize the two circles. Last confirmed remote 2a5bf29.

OpenAI Codex. separated_weight.md tilts the binomial costs of
P(g)+b h^p and enlarges the inverse circle. All Goodman rows
hold for deg P≤2p/5 at p≥1600, or deg P≤81p/200 at p≥16000.
The cubic list left gaps at .41. Exact separated_weight.py
passed 200 cells with 764 Bernstein leaves, and the rational
threshold checks. Informal analysis, no Lean promotion. Next
try varying the power ratio and filters across coefficient
cells. Last confirmed remote e533dd5.

OpenAI Codex. separated_contours.md raises the degree slope
for P(g)+b h^p to 11/25 at p≥10000. Integrate the individual
residue summands on different contours while keeping the
same cubic filter. Convexity leaves four endpoint estimates.
Exact separated_contours.py checked 100 cells, 12 filters and
453 Bernstein leaves. Informal analysis only. Next vary the
degree ratio and further subdivide the input indices.
Last confirmed remote 641ab33.

OpenAI Codex. separated_third.md reaches deg P≤23p/50 at
p≥18000 using three contours and filter power floor(q/3).
Five missed cells were filled by rounded averages of two
cubics each. Exact separated_third.py passed six threshold
tests and 563 Bernstein leaves on 100 cells. Informal
analytic proof only. Next exploit higher-order information on
the reciprocal map. Last observed publication 62bb99c.

OpenAI Codex. separated_four.md increases the slope to 93/200
at p≥34000 with an adjusted weight and four contours.
Adaptive bisection and interpolation of 21 proposal rows
suffice. Exact separated_four.py verified 117 cells, 898
Bernstein leaves and eight endpoint comparisons. Informal
proof only. Next exploit the shape of the image of the
reciprocal map. Last observed publication fa39279.

OpenAI Codex. separated_radial.md combines a normalized omitted
value estimate with the area theorem at two radii. The informal
all-row conclusion reaches deg P≤floor(.47p) at p≥34000.
Exact Python checked seven contours, fourteen endpoint tests
and 1012 Bernstein leaves. No new Lean result. Next sharpen
the disk bound via additional exterior constraints and examine
the barrier near half the degree. Last confirmed remote 9c116f1.

OpenAI Codex. separated_shorter.md reallocates a fixed pole
budget between q and the cubic power. The sufficient degree
is floor(.473p) from p≥16000. Exact Python passed 200 cells,
2335 Bernstein leaves and fourteen endpoint tests. Informal
analytic argument. Next vary the fraction of cubic factors
by second-coefficient cell or add another filter order.
Last confirmed remote 0ea8da1.

OpenAI Codex. separated_quartic.md gives the informal all-row
conclusion for P(g)+b h^p at deg P≤floor(12p/25), p≥24000.
The common quartic uses a smaller tilt and permits signed
coefficients. Exact separated_quartic.py passed fourteen endpoint
tests and 1195 Bernstein leaves on 100 cells. Cubics with the
same tilt did not reach this slope in the search. Next vary the
quartic power and sharpen the outer disk estimate near |a|=2.
No Lean promotion. Last confirmed remote c0b784e.

OpenAI Codex. separated_strip.md uses a joint area inequality
for F,F² and a strip inequality from oddifying at two omitted
values. The informal all-row conclusion for P(g)+b h^p reaches
deg P≤floor(97p/200) from p≥25000. Exact separated_strip.py
passed 14 endpoints, 100 cells and 1124 Bernstein leaves.
No Lean promotion. Next retain the exact square-root constraint
and use more coefficients of the odd exterior maps. Last
confirmed campaign tip 790998f.

OpenAI Codex. separated_sixteen.md reaches deg P≤floor(.489p)
from p≥25000 using a third exterior polynomial and sixteen
contours. The two-power trial failed near A=1.428. Exact Python
passed 32 endpoint tests, 101 cells and 2322 Bernstein leaves.
The analytic proof remains informal. Next refine the angular
constraints and optimize near the half-degree barrier. Last
observed Goodman publication fc67ee4.

OpenAI Codex. separated_fortynine.md reaches deg P≤floor(.49p)
at p≥54000 with an extra interpolation knot at 1.98. A numerical
trial retaining 1.97 failed the .025 contour test. The revised
exact Python certificate passed 32 endpoint tests, 107 cells
and 2632 Bernstein leaves. Informal analysis. Next clip the
disk by rational ellipses from the two omitted values. Previous
Goodman publication c688640.

OpenAI Codex. separated_stopping.md uses a positive-step walk
and squared norm inversion to lower the 49/100 degree threshold
from 54000 to 32600. Exact Python checked 80 hitting identities,
the price estimates and 2632 Bernstein leaves on 107 cells.
Informal analytic argument. Next optimize the tilt with the
inverse circle at 1/W and use the actual hit probability.
Previous Goodman publication 94343ee.

OpenAI Codex. separated_491.md raises the sufficient degree
ratio to 491/1000 at p≥32600 with inversion at 1/W. Exact
separated_491.py checked the price, 32 endpoints and 4263
Bernstein leaves on 153 cells. Extra proposals near A=1.974
resolved a failure on t=.67. The analysis remains informal.
Next exploit the hit probability and stronger angular bounds.
Last Goodman checkpoint c79a234. Publication of this update
is pending.

OpenAI Codex. separated_492.md reaches degree floor(.492p)
from p≥31000. The sharper strip, adaptive third contour and
exact walk hit probability yield an informal theorem. Exact
Python checked 80 hitting identities, 38 price endpoints and
4919 Bernstein leaves on 154 cells. An earlier single-contour
trial on [.09,.152] failed near A=1.60. Next retain the
complex modulus of A²−D² to bound angles in the outer disk.
No Lean promotion. Previous Goodman checkpoint cdff7c3 was
confirmed on GitHub. This checkpoint awaits publication.

OpenAI Codex. separated_493.md uses the order −5 coefficient
of both odd maps and a common complex linear functional.
The informal all-row result reaches floor(.493p) at p≥31000.
Exact Python checked 80 identities, 38 endpoints, 119 cells
and 3466 Bernstein leaves after replacing knots near A=.84.
Next use the modulus of A²−D² near the outer boundary and
vary the functional with angle. No Lean promotion. Previous
Goodman checkpoint 729599d confirmed on GitHub. Publication
of this advance is pending.

OpenAI Codex. separated_494.md adds a second constraint
on the real exterior coefficients by compressing the joint
area inequality. The informal all-row conclusion reaches
degree floor(.494p) at p≥31000. Exact Python passed 80
identities, 108 endpoint comparisons across three tables
and 5525 Bernstein leaves on 167 cells. Extra proposals
fixed a t=.56 test near A=1.97. Next combine the compression
with higher Faber polynomials. No Lean promotion. Last
confirmed Goodman checkpoint fe5e2b5. Publication pending.

OpenAI Codex. separated_loewner.md derives nested disks for
radial Loewner evolution. The resulting sharp radial estimate
|F(Z)|≤1/t+t improves every radius in separated_494.md.
Exact Python verified a polynomial identity by interpolation
on 25 points and checked nineteen radii. The argument uses
the classical Loewner–Kufarev representation and remains
informal. A trial at .496 with existing cuts failed near
A=1.50. Next optimize contour switches using the sharp bound.
Last confirmed Goodman checkpoint 6b9f2ff. Publication pending.

OpenAI Codex. separated_half.md reaches degree floor(p/2)
from p≥32600 for all Goodman rows of P(g)+b h^p. A quadratic
Loewner loss controls the angle of the second coefficient
to the reciprocal. The filter exponent is reduced to keep
the cutoff strictly below p. Exact Python passed 38 endpoint
tests and 13712 Bernstein leaves over 115 cells. The analytic
theorem is informal and uses the classical representation.
Next allow degree beyond half by charging the remaining
powers to each contour separately. Previous Goodman
publication f989eeb confirmed. This checkpoint awaits push.

## 2027-01-02 restoration

Restored the complete pre-deletion tree from commit 2bc081f0 (the union
of 3be17352 and 6966102a). The verified Goodman revision 103 tree is
back at its audited paths. Current auxiliary moment-envelope work is
ported to .build/projects/GoldmanConjecture/ (scripts and
MOMENT_ENVELOPE.md) and GoldmanConjecture/Auxiliary/DiscreteMomentGap.lean.
It sits beside, and does not alter, the old verified Goodman tree.
