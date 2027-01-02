# Bloch

## Prior session — informal, unchecked

Candidate gain 1.7e-8 above sqrt(3)/4 via Julia, Harnack, Fourier bounds and Rouche comparison with s²/2 on a square-root component. Earlier 2e-6 argument failed the radius check.

## 2026-12-15 recovery and conditional angular experiment

In `BlochsConstant/BlochFresh/Core.lean`, B is the supremum of lower endpoints L for which every normalized analytic map of the open unit disk (f(0)=0, f′(0)=1) has a holomorphic right inverse into the unit disk on some disk of every radius 0<r<L. Mere image coverage is insufficient. Revision 59 reports a complete exact lower replay at 0.44856406, conditional on the analytic reductions. Revision 58 is recorded as passing the full host gate at 0.44856268. The Green zero extension on the upper side still needs weak-gradient identification, area transport, density and global deformation realization. No new unconditional endpoint is claimed. The prior Julia lead lacks a recoverable derivation.

Run `python3 -B research-campaign/bloch/hybrid.py` at the repository root. On the branch where every antipodal projection is at least 0.4485705, use the revision 56 nonnegative multipliers on the even coefficients. At a common derivative sample z aggregate complex support normals with their dual weights into η. The support bound for the truncated derivative minus one is
`|η| ((1−|z|²)⁻¹+tail) − Re η`.
This preserves the linear form and can reduce the sum of individual support costs by triangle inequality. Similarly use one aggregated normal on the a₂ coefficient disk. Fixed-point products use the inherited outward error budget, with the sum of grouped norms rounded up and the number of groups plus six covering the coefficient row and the three atom products. All 26 revision 59 record values improve strictly in exact arithmetic, with best gain greater than 1.81×10⁻¹⁰. For seven missing corners use the analytic bound and available revision 54 records. Eight of the twelve revision 58 frontier cells improve strictly via revision 47 interpolation and four are unchanged. All twelve exceed 0.44856919. This subset does not cover the domain and cannot lift the global endpoint. Next pursue improved shifted-circle curvature and a larger antipodal threshold before replaying the whole partition.

Python-only experiment. No new Lean verification. Local branch research/five-codex, publication pending.

### Shifted circle curvature lemma (informal)

Assume the normalized derivative envelope |f′(z)|≤1/(1−|z|²). Put q=0.73, b=0.86 and M=1/(1−q²). On |z|≤q, Schwarz–Pick applied to (1−b²)f′(bζ) gives
`|f″(z)| ≤ b / ((1−b²)(b²−q²)) = M₂`.
The constant boundary-valued case is immediate. In a quadrant let u=exp(iθ), θ=constant+2 atan(t) for t∈[0,1], z=A₀+S u, S=0.59, and H=(f(z)−C₀) conjugate(u). Then
`H″ = −θ′² S² u f″(z) + (iθ″+θ′²)(S f′(z)−H)`.
The absolute value of the second scalar factor is 4/(1+t²)^(3/2), at most 4. Radial integration from zero gives |f(z)|≤qM. Thus
`|H″| ≤ 4(S² M₂ + S M + q M + |C₀|) < 34.156`,
down from 75.7343 approximately. The real part has the same curvature bound. The error on a grid interval of length 1/64 is at most this bound divided by 32768. Raising the allowed antipodal threshold by δ subtracts exactly λδ from the former dual lower bound, since its original upward rounding remains safe after adding the exact increment. The 256 samples include the first point of each quadrant and wrap around at the final endpoint.

Run `python3 -B research-campaign/bloch/transfer.py` to verify the exact arithmetic consequence of the existing revision 56 shifted gate. Its target 0.4486 alone suffices. The curvature saving minus 0.00000048 times the largest of the 256 multipliers leaves a shifted lower bound strictly above 0.44859228 at the raised threshold 0.44857098. This calculation assumes the original shifted certificate and the informal lemma above. The complementary angular branch now has a stronger premise. Any angular bound at the old threshold remains valid there. A full angular replay is needed before claiming a global numerical improvement.

### Angular minimum test, 2026-12-15

Recovered `/workspaces/aimath-four-projects` at eb0b3b1 read-only. Its Bloch entry is the prior five-line informal lead already preserved above. Replayed `hybrid.py` and `transfer.py` successfully. The new test improves the shifted branch by using angle itself and retaining the Schwarz–Pick factor.

Let y(θ) be the real part of H above, parameterized by θ. Then
`y″ + y = Re(S f′(z) − S² u f″(z))`.
Within one quadrant |z|² is monotone since A₀ is positive imaginary. Let q² be its larger endpoint value on the sample interval. For q<b<1 put K=b/((1−b²)(b²−q²)). Schwarz–Pick gives
`|f″(z)| ≤ K(1−(1−b²)²|f′(z)|²)`.
Maximizing the resulting quadratic in |f′| bounds y″ + y by
`C = S²K + 1/(4K(1−b²)²)`.
For each interval take the smallest such bound among 44 rational choices of b.

Suppose the global minimum m were below target L, attained in this interval. The derivative vanishes there by periodicity. Since y ≥ m, integration gives y ≤ m + (C−m)d²/2 at either endpoint, where d is the angular distance from the minimum. This is strictly less than L + (C−L)d²/2 because the entire interval has angular length less than one. For lower endpoint values A,B≥L write a=2(A−L)/(C−L), b'=2(B−L)/(C−L). The length would exceed √a + √b'. But the arctangent subtraction formula bounds it above by W=2(t₁−t₀)/(1+t₀t₁) on this quadrant, including its terminal point at t₁=1. We rule out that strict inequality by checking
`max(0,W²−a−b')² ≤ 4ab'`.
This argument also applies if the minimum lies at the boundary.

`python3 -B research-campaign/bloch/shifted_floor.py` passed the 256 exact rational comparisons using the inherited revision 56 shifted sample floor and the original dual weights. It raises the admissible antipodal threshold from 0.4485705 to **0.448571146** while retaining the shifted target **0.4486**. Conditional on the analytic hypotheses, old lower certificate and the informal proof above. The complementary angular branch still needs its own transfer and coverage. No Lean or global endpoint promotion. Publication pending coordination.

### Moving the target center and repricing corner estimates

The largest antipodal multipliers cluster around angles in the upper half-plane. Replacing c by c−iη increases y by η sin θ. This satisfies a homogeneous second-order equation, so the entire y″+y cap above is unchanged. The source circle is unchanged as well. The adjusted center need not equal f at its source center. The same positive radial projection on the boundary keeps the winding number one for every point of the target disk.

`python3 -B research-campaign/bloch/center.py` searches conservative linear constraints on η, requiring a margin (C−L)W²/8 at both ends for each interval. The final, sharper two-endpoint check above succeeds with rational offset **0.00187**, target center **0.14913i**, threshold **0.44857182** and radius **0.4486**. This is a conditional exact consequence of the inherited shifted sample floor. No optimality of the offset is asserted.

`python3 -B research-campaign/bloch/transfer_cells.py` checks all twelve stored revision-58 frontier cells at the raised threshold. For each of the 26 revision-59 records and two supplementary revision-54 records, raising the antipodal threshold by δ adds exactly δ times the sum of the three nonnegative dual multipliers to the pre-existing lower bound. At the remaining five near-antipodal corners use the independent odd Parseval loss without the conditional energy refinement. For that comparison the old floor is 0.448568993414 and the new one **0.448570313414**, exceeding 0.448570313 by exact rational comparison. These are minima over a subset and remain subject to the analytic reductions. The full partition has 1512 retained cells. No published lower endpoint or Lean result is raised by this experiment alone.

### Exact shifted samples, 2026-12-15

The earlier center and conditional twelve-cell checks are published
at 0a7d6a7aef772a16a124e2f7f9b9aed968681063 on research/five-codex.
The recovered sample_center.py now verifies a fixed rational choice.
Run `python3 -B research-campaign/bloch/sample_center.py`. It recomputes
all 256 shifted dual lower values, checks them against the prior floor,
reuses the original nonnegative multipliers and checks both endpoints of
every interval by the angular minimum test. The comparison succeeds for
exact center **0.0981335i**, threshold **0.44860164** and shifted radius
**0.4486**. Using actual sample slack allows a much larger center shift
than the uniform floor. The discrete search reached 0.448601642 with
a different offset. Only the fixed rational choice is used downstream.

These are exact arithmetic implications conditional on the normalized
derivative envelope, coefficient bounds and angular minimum lemma.
The antipodal condition is a single upper bound in this branch.
Coverage for the complementary branch needs an independent replay
across the full angular partition. No new Lean promotion.

### Direct verification of the angular partition

`python3 -B research-campaign/bloch/slab_cover.py` recovers the exact 1512
retained cells by replacing the revision-50 parents inside the revision-47
list. Across 253 consecutive closed horizontal-coordinate slabs it
enumerates all vertical gaps, proving disjoint interiors. Each of the
21 missing rectangles fails the canonical inequality already at its
lower-left corner. Since t²(3−t²)v + 3t² increases on the whole parameter
rectangle, their closures are redundant. The combined area is exactly
3/5 and the independent closed slab sweep also passes. This standalone
geometry check says nothing by itself about the numerical lower bounds.

### Angular curvature from a double zero

Assume the normalized derivative envelope |f′(z)| ≤ 1/(1−|z|²)
with f′(0)=1. Then f″(0)=0 by taking the directional derivative at
the maximum of (1−|z|²)²|f′(z)|². Put R=.59, b=.829, a=1−b²,
ζ=R exp(iθ)/b and t=R/b. The map g(w)=a f′(bw) maps the open disk
into itself. The order-two Schwarz lemma applied to (g−a)/(1−ag)
gives g=(a+w²h)/(1+aw²h), with |h| ≤ 1. For
y=Re(exp(−iθ) f(R exp(iθ))) one obtains

    y″+y = (R/a) Re(g(ζ)−ζg′(ζ)),
    g(w)−wg′(w) = a−(1−a²)w²((1−aw²h)h+wh′)/(1+aw²h)².

Write r=|h(ζ)|, c=t/(1−t²), v=at². Schwarz–Pick for h and the
inherited affine bound y ≥ .55−.135 imply

    y″ ≤ .175 + R(1−a²)t²/a · (c+r+(v−c)r²)/(1−vr)².

The rational maximum occurs at r=(1+2cv)/(2c−3v), giving y″ <
1.838257. The recovered draft omitted R−.55 in the computed cap.
Adding it still passes the same strict bound. A common moving rotation
may freeze any one of the three directions over each interpolation
interval. Endpoint estimates are uniform over the common phase, so
the best of these three estimates survives nested interpolation. The
canonical weights are nonnegative there. This also follows from
w3=(1−t²)(1+t²v²)/(2(1−t⁴v²)) for the angular variables t,v.

Exact Python check with python3 -B research-campaign/bloch/curvature.py
improves seven of the twelve frontier cells at raised threshold .44860164.
The minimum exceeds .44860013 and stays unchanged. The analytic argument
is informal and the twelve cells alone give no global endpoint. Remote
publication of this extension is pending. Next apply this cap in a full
replay and sharpen the phase choice beyond the three frozen directions.

### Moving phase and a tangent to the even energy budget

Use the same hypotheses at R=.59 and the raised antipodal threshold
A=.44860164. In moving.py the common phase velocity can also subtract
the barycentric angular velocity or half an individual velocity.
Each smooth choice has an antiderivative and an arbitrary integration
constant. Enclose the coefficient 2w′g+w g′ of the angular derivative
as a single interval after this subtraction. This gives a small further
gain on one of the twelve frontier cells.

A larger change comes from the even coefficients. For radius ρ let
C=(1−ρ²)⁻²−1 and let M and S be the inherited squared dual norm upper
bounds of the even and odd parts. The even norm uses modulus at most
one for every angular moment. Let E≥A be the weighted even projection
including R, z=R−E and d=R−A. The contribution x to z at degree two
satisfies |x|≤u=R³/3 by the normalized coefficient bound. Its squared
norm scale is m=u²/ρ⁴. By Cauchy–Schwarz, even Parseval energy is at least

    x²/m + (z−x)²/(M−m).

At z=d minimize this over x≤u, obtaining x₀=min(u,dm/M) and value F.
Set λ=(d−x₀)/(M−m). The tangent plane there has x derivative
2(x₀/m−λ), either zero or nonpositive with x₀=u. Therefore energy is
at least F−2λ(E−A). Write H=C−F>0. The odd loss is at most
√(S(H+2λ(E−A))). If λ²S≤H, this is at most √(SH)+(E−A)
by squaring. Thus the total projection is at least A−√(SH). Unlike
a bound at E=A alone this also covers arbitrarily large E.

Run python3 -B research-campaign/bloch/tangent.py. Exact arithmetic
improved five of 33 nodes and three cell bounds, raising the twelve-cell
minimum above **.4486006987**. Only these twelve cells have been compared
at this level. The tangent argument remains informal, conditional on
the normalized envelope and antipodal hypothesis. No Lean promotion.

### Source-disk Green identity

See flux.md for a direct informal derivation of E=−∫∇u·(T−I)∇R≤W,
and zero-trace gradient approximation. It uses local inverse branches,
a rotated angle gradient and logarithmic cutoffs at the discrete
exceptional set. The proof avoids global area transport, radial ACL
and an assumed density result for this self-test. It still requires
bounded correction near the pole, the Stoilow data and finite forcing
mass. Exact Python regression in flux.py passed 6,200 matrix-vector
and 114,788 admissible scalar tests. The analytic argument needs Lean
formalization. The global deformation and quantitative forcing control
remain open. Publication pending.

GitHub research/five-codex last observed at 181db46. New local work is pending publication after HTTP 403.

The regular-value supplement in flux.md also proves the logarithmic
identity informally when K is holomorphic and regular near zero. A
standalone pinned Lean check of GreenFlux.lean with -j1 and warnings
as errors passed for stream, forcing and cutoff. All three depend only
on propext, Classical.choice and Quot.sound. These are algebraic
components of the proof. Neither the analytic argument nor the full
project received a new Lean certification here.

### A smaller conditional upper candidate from the entire central face

Assume the centered triangle is undeformed, with the three side
geodesics having centers C times the cube roots of unity up to rotation,
C²=(5+3√3)/2 as in R24. Each geodesic has radius √(C²−1). For a ray
whose nearest such axis is at angle θ∈[0,π/3], the first exit occurs at

    ρ(θ) = C cos θ − √(C² cos² θ − 1).

Indeed the chosen axis maximizes the dot product and C>2. Therefore
the normalized integral of |∇R|² over the complement, R=−log|z|,
is B=(3/π)∫₀^{π/3} acosh(C cos θ) dθ. This integrand is concave
because cosine is positive concave there and acosh is concave
increasing above one. The midpoint average on 64 equal intervals
bounds B from above. This exploits the whole face and replaces
the inradius estimate 1.46 from R29 by **1.200806**.

Run python3 -B research-campaign/bloch/triangle.py. Machin's formula
with alternating bounds supplies π>3.14159265. The degree-12 cosine
upper partial sum at each reduced angle and degree-14 cosh lower
partial sum at the proposed positive value prove every comparison
exactly. Floating point only proposes values. The rational midpoint
upper average is 1.200805925. At t=.000214 the R15 checker verifies
all 27 face matrices for energy coefficient 3.000001 and shape
coefficient 1.125001. Under q≤−.002022 the gain

    .002022 t − (3.000001 B + 1.125001)t²

exceeds .0000002162. Using the existing AG enclosure and the R29
witness hypotheses at this parameter, the new **conditional**
candidate is **.47186155144**, below .471861565876. This does not
construct the deformation, verify its radius cap or establish its
first variation. It assumes the stated central support geometry and
the same integral normalization dA/(2π) as the flux argument.
No unconditional upper endpoint or Lean promotion. Publication pending.

### Two adjacent layers

The sign-change and geodesic-word arguments in shells.md improve
the preceding conditional upper candidate to **.471861514218** at
t=.000292. This uses the additional reflected-face geometry. The
rank-one restriction alone fails for differences such as (−2,1,−2),
so the adjacent-layer proof tracks the first two steps explicitly.
Exact arithmetic checks passed in shells.py. No new Lean result.
Next integrate the direction-dependent second and third crossings.
Publication pending.

### Direction-dependent reflection and antipodal interpolation

The directional refinement in shells.md and angular_layers.py gave
a conditional **.4718615** upper candidate at t=.000322. The 16,384
bins for each of the second and third crossing layers and all exact
matrix tests passed. This remains subject to the geometric and
analytic hypotheses above.

For the lower track, antipodal_strip.py checks the full rectangle
[.05,.4] × [.974995,1] at **.44860164** under the antipodal
hypothesis. Interpolate horizontally at v=.974995 and then vertically
to the exact antipodal edge at v=1. Four of 73 intervals failed at
first. In these cases start instead at a wider horizontal interval at
v=.95 containing the shorter interval. The improved common endpoint
bound is valid across the needed subinterval, and vertical interpolation
can use the longer segment. All 73 pass with exact rational arithmetic.
This rectangle is only part of the parameter region. No Lean promotion.
Publication pending.

### A different deformation using mirror antisymmetry

As detailed in mirror.md, replacing the signed primitive by half
its difference with its vertical reflection preserves first variation
and removes *all* deformation on the three neighboring faces. This
saves one entire crossing layer. The exact checks in mirror.py give
a conditional upper candidate **.471861448466** at t=.000430.
The proof also constructs the local branching needed by RawFaceCover31
from the homotopy. The centered R13 tessellation and first-variation
data remain assumptions. No new Lean check. Publication pending.

### Complete conditional lower replay at .4485655

Run python3 -B research-campaign/bloch/angle_cover.py. The first attempt
at .448565 missed four cells at a shared corner t=83/320, v=794993/800000.
The circular dual there gave only about .448564877. Interpolating instead
from d=394997/400000 to the antipodal edge v=1 gives the uniform bound

    y(d)+(A−y(d))(v−d)/(1−d)−M(v−d)(1−v)/2 > .44881391,

with M from moving.py and A=.44860164. The revised exact replay passed
**.4485655** over all 1,512 cells with 1,933 distinct corners. The
minimum was approximately .448565544977, with zero outstanding cells.
In conjunction with the previously checked shifted sample_center.py
branch at .4486 this raises the conditional lower candidate above R59's
.44856406. The full analytic reductions, source audits and Lean promotion
are separate obligations. No change to the certified endpoint.
Next combine the antipodal rectangle with horizontal anchors near t=0.

### Tracking distinct shear axes

The ordered.py proof in mirror.md tracks possible nonzero signs
through ten successive crossings. Third-tier cost starts only after
three distinct post-central axes, with all tiers conservatively active
at the depth cap. Exact rational bins and matrix checks gave the
conditional candidate **.471861432182** at t=.000464. No new Lean
certification. Publication pending.

### 2026-12-16 — twelve crossings with Bernstein projection bounds

Recovered the five-project branch through confirmed GitHub checkpoint
52db0dd, the sibling checkout's informal first lead, and the normalized
right-inverse definition in BlochFresh/Core.lean. The previous conditional
lower checkpoint .4485655 remains intact. The longer-axis stretch.py
experiment is being replayed separately.

The rational Bernstein projection argument and arctangent bin weight
in bezier.md improve the conditional upper candidate to **.471861432040**
at t=.000464. Run python3 -B research-campaign/bloch/bezier.py. All
8,192 bins, 27 matrix cases, and the tier tests passed with exact
comparisons. Gain is above .000000469234. This tightens the previous
.471861432182 calculation. The geometric realization and analytic
first-variation assumptions persist. No new Lean proof. Next isolate
tied exit bins and subdivide only those where the competing prefix
changes a tier. New files await coordinated publication to research/five-codex.

Publication confirmed on GitHub research/five-codex at f202430, including Goodman 08e24f2 and Bloch f202430.

### Complete stretch replay and integrated projection bounds

The previous uncommitted stretch.py passed python3 -B
research-campaign/bloch/stretch.py. The 1,512 original cells split into
350 covered by the antipodal rectangle (73 rational intervals) and
1,162 interior cells, with 1,428 distinct interior corners. Circular
pricing left 149 weak cells at **.44857**. The analytic, tangent and
conditional dual updates on their 240 corners resolved all of them
before the longer interpolation loop. The printed minimum was about
.44857183558443. The exact asserted threshold is .44857. This raises
the conditional lower candidate from .4485655, with the prior shifted
branch at .4486 and threshold .44860164. No unconditional endpoint or
Lean promotion is asserted.

The new mean_angle.md derivation integrates the excess above one
against the angular Jacobian before applying concavity of acosh.
python3 -B research-campaign/bloch/mean_angle.py passed exact checks
on 8,192 bins and all 27 face cases with coefficient below 1.053063,
giving the tighter conditional upper candidate **.471861432018**.
An early development run reused the depth counter and erroneously lost
two tiers. The corrected version keeps the variables distinct and
asserts nontrivial lower checks on all three masses. The conditional
assumptions in mirror.md remain necessary. Next focus on the shared
interior corner t=49/8000, v=13/20. Pending coordinated publication.

Weighted parity refinement. python3 -B research-campaign/bloch/weighted.py
passes exact comparisons at (49/8000,13/20). The unweighted tangent
falls below .448571. Multiplication by a quadratic gives over .44858304
and a quartic gives over .44858305218. See weighted.md for the informal
argument. These are conditional single-node estimates. Extending them
uniformly remains open. No Lean claim. Pending coordinated publication.

Weighted coverage reached conditional **.448575** on all 1,512 cells
in python3 -B research-campaign/bloch/weighted_cover.py. Of the 1,162
interior cells 154 needed refinement using 243 corners, then none
remained. The weakest cell was [1/80,1/40] × [0,1/10]. This run used
the quadratic multiplier with two rounding operations in the recurrence.
A follow-up replay with the quartic-capable evaluator's one extra unit
of rounding allowance is underway. No new formal certification.

After publication of weighted_cover.py in f1670d0, an independent
two-sided interpolation at (1/32,17/20) was tested. Its circular
certificate falls below .448579. Applying the moving-frame second
derivative bound M between sampled endpoints x<h<y gives the chord
value minus M(h−x)(y−h)/2, valid for every common rotation. Using
horizontal neighbors gives over .4488683, vertical over .4488339.
Both exact checks passed in python3 -B research-campaign/bloch/bridges.py.
The application to the full conditional cover is pending.

The complete current evaluator replay passed at **.44858** via
python3 -B -u -c 'from weighted_cover import *; refined(Q(".44858"))'
from research-campaign/bloch. This target now runs by default. Of
1,162 interior cells, 160 needed price refinement (258 nodes), then
five needed longer interpolation (14 nodes), and one needed the final
curvature bound. None remained. The printed minimum .4485800290559992
occurred near v=.9. This supersedes .448575 conditionally and does
not require the independent bridges.py argument. No Lean claim.

Two particularly weak corners of the .44858 cover now exceed .44860164
individually. python3 -B research-campaign/bloch/bridge_samples.py
passes exact comparisons at (49/8000,3/5) and (183/16000,9/10) with
fixed bracketing neighbors. Both old prices are below .448582. These
are conditional node results only. The broader adaptive test now
targets .44859.

python3 -B research-campaign/bloch/bridge_cover.py passed the full
conditional **.44859** test. Of 1,162 interior cells, 171 received
price refinement at 275 nodes. Then 48 remained weak. Two-sided
interpolation over the three nearest neighbors on each side of the
104 remaining candidate corners sufficed in one sweep. All updates
use already established lower bounds and preserve validity under
every common rotation. The smallest printed value .448600100688
motivates a repeat with an explicit final assertion of .4486.

All 256 shifted samples in python3 -B research-campaign/bloch/matched.py
passed the exact angular minimum test at **.4486006**, threshold
.44860164, center .0981335i. This is a shifted-only improvement under
the same analytic assumptions. The complementary branch must also pass
before claiming this combined threshold.

The explicit exact **.4486** assertion in bridge_cover.py passed on
all 1,512 angular cells with the 73-interval strip and one bridge
sweep. Together with matched.py this reaches a combined conditional
lower .4486. The minimum printed .448600100688 near (33/80,.99999).
No analytic assumption has been discharged by this replay and no new
Lean theorem is claimed. Publication pending after 97bbfbf.

### Adaptive angular cost and exact matrix refinement

python3 -B research-campaign/bloch/adaptive.py passed. In each initial
bin of mean_angle.md, split at the midpoint if two exit candidates
survive or one candidate straddles projection one. Recurse at most
six levels. This partitions all 8,192 bins into 10,000 leaves. Apply
the same Jensen upper estimate per leaf, multiplying by its exact
dyadic length. The weight sum retains full coverage regardless of
whether the pruning criterion catches every possible change. In the
separate crossing recursion charge every remaining axis at depth 16.
With t=.00046417, the three exact remainder coefficients are bounded
by 1, 1.500603218 and 3.000000728. The shape inequality holds with
9/8 exactly for all 27 faces. Combined cost below 1.05306196 yields
gain above .00000046928003 and conditional upper **.471861432017531**.
The geometric and first-variation assumptions in mirror.md remain.
No Lean certificate. Pending publication.

### Strict normal-component saving

A new independent geometric refinement of adaptive.py in face_loss.md
pulls six second-layer faces back to central coordinates. Orthogonality
of the threefold derivative series and a disk-area Cauchy argument
give a positive normal-component loss even if every possible first
shear is active. python3 -B research-campaign/bloch/face_loss.py
passes the exact scalar tests, saving >.00024 from Green cost and
giving conditional upper **.471861431994**. The informal proof requires
the specified reflected development and mirror assumptions, including
the first-variation estimate. No Lean proof. Next optimize the disk
radius and use a sharper central image area bound.

The exact **.4486006** angular check now passed via
python3 -B -u -c 'from bridge_cover import *; replay(Q(".4486006"))'
in this folder. After first pricing 183 cells needed 287 corner
updates, then 74 needed 142 bridged corner updates, then none.
The printed minimum .4486006397231762 is near t=.001, v=.05.
The independently checked shifted() returns exactly .4486006, hence
the combined conditional candidate rises to **.4486006**. The short
paired.py wrapper repeats both calculations. No Lean promotion.

### Two orthogonal Green modes

harmonic.md and python3 -B research-campaign/bloch/harmonic.py
replace the prior six-disk loss by **>.005019**. The key is to use
the central and three adjacent flat faces to control the derivative
norm on a larger disk and to retain a first harmonic orthogonal to
the constant test in the threefold invariant weight. The resulting
conditional upper is **.471861431508**. The exact rational checks
passed after correcting an initial square-root rounding expression
that failed its own upward-bound assertion. This is conditional on
the same geometry and analytic assumptions, with no Lean promotion.

Harmonic.lean passed the coordinator's pinned 4.37.0-rc1 targeted
Lean check with warnings fatal. The three theorems tail, six_disks
and comparison each report only propext, Classical.choice and
Quot.sound. They formally prove an arithmetic tail bound, a two-test
variational deduction of the .005019 saving and a cleared upper
comparison. The moment estimates, quadratic variational inequality
and global analytic inputs remain assumptions. This does not
formalize the Bloch inequality.

### Reflection sign and inradius iteration

New reflection_gain.md uses the flat midpoint reflection equation
to show h₃>0 after a four-step inradius bootstrap. Both moment
numerators benefit from this sign. python3 -B
research-campaign/bloch/reflection_gain.py passed the crossing,
area, quadratic-field and loss checks. Saving >.007896 gives the
conditional upper **.471861431215** with the normalized mirror and
development hypotheses. This proof is informal. It uses the same
two-test mechanism as Harmonic.lean with sharper inputs and does
not upgrade the formal endpoint.

The shifted branch now reaches the full current antipodal assumption
value **.44860164**. python3 -B research-campaign/bloch/capped_shift.py
passes all 256 exact interval comparisons at unchanged center .0981335i.
This is shifted-only. The paired lower remains .4486006 pending the
next complementary angular computation.

### Twelve more disjoint test disks

wings.md and wings.py add two off-center disks per second face,
using mean-square variation in translated coordinates. Exact Python
comparisons passed with combined saving >.0106859 and conditional
upper **.471861430932**. This uses disjointness to add the new
contributions to reflection_gain.py. It remains an informal argument
with the same analytic hypotheses. No new Lean assertion.

### Peak of the hyperbolic derivative

metric_peak.md gives a new informal geometric lemma under the stated
reflection and branching assumptions. The two components of the flat
metric gradient satisfy a coupled Neumann boundary cancellation on
a 30-60-90 sector. Testing their negative parts puts the maximum of
the normalized hyperbolic derivative at the center. The resulting
global Parseval bound controls translated disks farther towards the
vertices. python3 -B research-campaign/bloch/packing.py passed all
exact comparisons after handling the denominator sign change in
the outer disks. The 54-disk saving exceeds .028091, giving the
conditional upper **.471861429162**. This uses the same deformation
and variation assumptions plus the stated geometric lemma. No new
Lean result.

### Dihedral six-direction estimate

orbit.md combines six projections with the same unknown derivative
direction before minimizing their quadratic form. This avoids the
derivative budget and replaces the translated disk packing.
python3 -B research-campaign/bloch/orbit.py checks 161331 cells
using integer singular-value error bounds. Saving >.04567137 gives
conditional upper **.471861427375** under the reflected geometry
and mirror assumptions. Informal proof and exact Python only.
A next direction is to retain the restricted phase from metric_peak
where the least singular direction would require a large phase.

### Correction of the second-face pole

The inversion formula in the original face_loss.md had −n² in
the numerator instead of −1. Its corrected constant moment is larger
by k+1, so the unsigned harmonic lower estimates survive. Disregard
earlier signed cubic, translated packing and uncorrected orbit claims.
The arithmetic Lean statements and metric peak proof are unaffected.
The corrected orbit.py passed all 161331 cells, saving **>.05128970**
for a conditional upper of **.471861426804**. This replaces all
prior directional estimates, under the same analytic assumptions.

### Independent lifted strips

New strip_certs.md replaces the original compact-cylinder variation
input by two explicit single-strip integrals and their opposite
mirror images. The inverse chart Schwarzian satisfies an elliptic
ODE, giving a Taylor recurrence with exact normalization checks.
python3 -B research-campaign/bloch/strip_certs.py passed the ball,
infinite-end and matrix tests. The two single-strip variations
are negative with magnitudes above .00031807 and .00013914.
Combined magnitude >.00091442 before three rotations. With the
corrected orbit and angular checks the resulting conditional upper
is **.471861236100**. This uses the stated analytic geometry,
deformation, Green comparison and radius assumptions. No Lean
promotion. Next enlarge the disjoint strip family at other heights.

### Fourteen selected strips

The seven negative variation intervals in strip_family.md are
strictly disjoint, proving disjointness of strips even at coincident
heights. Their mirrors contribute with opposite sign. The exact
Taylor checks in strip_family.py gave a one-sided sum above .000586.
The independent matrix check at t=.000826 gives conditional upper
**.471860967955** under the same analytic hypotheses. No Lean upgrade.
Next bound actual energy on these strips using conformal invariance.

### Variable amplitudes and measured strip energy

strip_weights.md computes Green mass by signed boundary integrals
over each finite chain and an end bound. A separate exact source
and flat coordinate overlap test gives 106 possible signed patterns.
The resulting matrix checks permit independent amplitudes on the
seven strip pairs. python3 -B research-campaign/bloch/strip_family.py
and python3 -B research-campaign/bloch/strip_weights.py both passed.
New conditional upper **.471860842601** with gain >.000001718414.
This avoids all previous directional and angular energy bounds.
The chart, Green and global geometry arguments remain informal.
strip_mass.py and strip_labels.py are numerical prototypes only.
Next exploit the sign correlations on the twelve triple overlaps.

### Transverse width compensation

strip_width.md adds an even normal displacement −.7501a² to the
odd shear of each retained strip. The exact shape check now gives
circumradius ratio ≤1, eliminating that penalty. Only four strip
families are needed. The full 106-pattern and edge tests passed at
python3 -B research-campaign/bloch/strip_width.py, giving gain
>.00000409429 and conditional upper **.471859721523**. Informal
analytic deformation with exact arithmetic, no Lean promotion.
Next integrate anisotropic tensor charges using the real parts of
the same strip integrals.

### Direct tensor integration

tensor_price.md retains anisotropic diagonal and cubic off-diagonal
components and measures them by the same strip integral. The exact
strip_tensor.py and tensor_price.py checks passed, as did the earlier
strip_width.py with the generalized routine. Gain >.0000055444004
gives conditional upper **.471859037278**, now using the independently
bounded midpoint scale α<.471861653452682. Informal geometry and
comparison, exact Python arithmetic, no Lean upgrade.

### Single-map bridge

reflected_bridge.md assembles the Coxeter reflection chart, Schwarzian
covariance, primitive gluing, homotopy, quasiregular factorization,
Green identity and inverse disk obstruction for the same deformation.
The new strip work does not need the compact cylinder integral.
Treat the endpoint as conditional on this informal proof and the
classical analytic inputs pending independent review. The full
global argument is outside Lean.

### Independent Simpson strip energies

The recovered strip_simpson.py now checks the endpoint contractions,
Machin normalization, signed Simpson enclosures and all 106 tensor
patterns at new amplitudes. Exact Python passed with gain
>.00000556908064. Conditional upper **.471859025632** under the
reflected_bridge.md assumptions. See strip_simpson.md. No new Lean
claim. The preceding tensor endpoint was published at adab733 on
research/five-codex. Next localize the overlap penalties to the
specific tiles where two or more shears actually meet.

### Local tensor overlap costs

local_price.py uses a separate scalar fee at each possible overlap,
with all 106 exact activation checks and individual Simpson tile
masses. This permits positive shear in family 5 and cheaper shear in
family 3. See local_price.md. Exact Python passed, gain >.00000572559089,
conditional upper **.471858951782** given reflected_bridge.md. No new
Lean claim. Next capture the positive correction energy discarded from
flux.md with test functions supported across deformed edges.

Simpson checkpoint published at 619425f on research/five-codex.

### Recovering positive energy in the comparison

disk_credit.py passed in exact arithmetic. It uses sixteen harmonic
modes per incircle and minimizes over possible collision partitions.
The new credit is >.00000016447355, giving conditional upper
**.471858874174** under reflected_bridge.md. The weak Poisson test
argument of disk_credit.md is informal. No new Lean claim. Next use
test disks crossing edges to capture changes of normal flux.

### Crossing edges with Poisson test disks

edge_credit.py certifies exact incidence matches by reflection-word
relations and prices thirteen real polynomial test functions on
each selected edge disk. Combining disjoint incircles and edge disks
gives credit >.00000020138575 and conditional upper **.471858856757**.
The analytic argument is informal under reflected_bridge.md. See
edge_credit.md. No new Lean claim. A radial-only edge calculation
yielded just .000000129925, below the incircle credit. Next resolve
more radial modes to approximate the normal flux jump, then optimize
the amplitudes jointly with these corrections. Previous published
checkpoints on research/five-codex include c6d1cd0 for local_price
and ca498a1 for disk_credit.

### Radial modes and simultaneous scaling (OpenAI Codex)

The recovered radial_credit.py exact arithmetic passed all 70 modes
and both amplitude choices. The scaled total gain exceeds .00000594318325
giving conditional upper **.47185884911** under reflected_bridge.md.
The derivation in radial_credit.md is informal. No new Lean claim.
Remote five-codex observed at 8efe819. New publication pending.
Next replace the coarse spectral constant by a finite trace bound.

### Exact trace and mixed-face price rebates (OpenAI Codex)

trace_credit.py passed exact spectral checks for 106 masks and harmonic
moments on 78 mixed faces. The unused price rebate exceeds .00000087948277,
giving conditional upper **.471858432079** under reflected_bridge.md and
the assumptions in trace_credit.md. This gain comes mainly from the
same-sign rotated shears. No new Lean result. Next integrate the price
rebate on corner disks and reoptimize amplitudes.

### Whole-face price integration (OpenAI Codex)

face_credit.py passed the exact recurrence and 90-panel quadrature
checks for all 78 mixed faces. The radial analytic identity and
vertex removal proof in face_credit.md give conditional upper
**.471857881289** under reflected_bridge.md. No Lean promotion.
Next optimize shear amplitudes using the mixed moments as a quadratic
correction and retain the exact final tensor tests.

### Direct mixed tensor interaction (OpenAI Codex)

The signed exact price, including 78 complete mixed faces and six
rechecked strip families, improves the conditional upper to
**.471856938938**. See direct_price.md. The search in explore_price.py
is numerical, and the final integer amplitudes were checked by
direct_price.py in exact arithmetic. No Lean promotion. The previous
endpoint .471857881289 already used the full-face formula. Next apply
the Poisson correction to this deformation.

### Signed pricing with Poisson tests (OpenAI Codex)

direct_correction.py passed the 106 trace checks and 70-mode edge
tests. New conditional upper **.471856609051**, given the same
informal assumptions. No new Lean assertion. The signed comparison
alone was committed at 80b7d23. A simultaneous rescaling is underway.

### Simultaneous scaling (OpenAI Codex)

The scaled six-family deformation is priced by rescale_credit.py.
The total gain exceeds .00001074223997 in exact arithmetic, giving
conditional upper **.471856584657**, still outside Lean. Next
try reversing the seventh variation to reduce interaction costs.

### Reversing an isolated variation (OpenAI Codex)

The seventh family now uses negative shear and the rigorous upper
endpoint of the variation magnitude. With the combined signed
interactions, the exact Python replay of reverse_shear.py gives
conditional upper **.471856579204**. See direct_price.md. The
analytic assumptions remain outside Lean. Next optimize using
the first-order projection of the correction energy.

### Support-specific spectral prices (OpenAI Codex)

local_spectrum.py recovers .00000081526400 of correction energy by
dividing each test by an individual spectral bound. The resulting
conditional upper is **.471856578090** under the same analytic
hypotheses, with an exact Python comparison and informal proof in
local_spectrum.md. No Lean claim. Previous remote 649ad75. Next
use the projected correction to reselect the amplitudes.

### Recovered projected optimization (OpenAI Codex)

The interrupted numerical search in explore_correction.py now has
an exact repricing in projected_price.py and an informal argument in
local_spectrum.md. The conditional endpoint is **.471856577237**.
No new Lean certification. Next sharpen the half-disk expansion
and include functions with an explicit derivative jump.

### Matched-interface kink tests (OpenAI Codex)

Two piecewise polynomial tests capture the diameter flux jump after
projection off 153 smooth modes. spectral_modes.md gives the informal
argument. spectral_modes.py verified the rational comparison, including
adaptive chart-tail bounds. The conditional upper is **.471856469152**.
No Lean claim. Next resolve the residual jump with a radial basis.

### Polynomial interface jumps (OpenAI Codex)

The 16 residual kink tests of kink_basis.md improved the conditional
upper to **.471856464146**. The initial π enclosure failed on the
sixth pivot. After a Machin refinement kink_basis.py verified all
pivots and energy comparisons exactly. Analytic assumptions remain
informal. Next replace the spectral divisor on each edge by a direct
integral with the local metric.

### Explicit metric energy (OpenAI Codex)

Exact Python integration of each glued trial against both tensor halves
improves the conditional upper to **.471856449119**. See metric_price.md
for the energy and regression checks. No Lean verification or removal
of the reflected bridge assumptions. Publication pending coordinator
check. Next optimize signed weights against the enlarged test basis.

### Adjusting all seven shears (OpenAI Codex)

The numerical explore_kink.py search added the sixteen projected
kink functionals to the signed shear response, using 153 smooth
modes. Exact Python repricing of its rounded output via signed_direct
and metric_price.tests (replay in kink_reprice.py) gave direct gain
above .000009876247806 and energy credit above .000001154869611.
The conditional upper is **.471856448349**. This modest improvement
illustrates a limitation of the surrogate model, which omits closure
selection and nonlinear tensor energy. No new Lean or analytic
bridge verification. Next test unused space on active edges.
Publication pending coordinator check.

### Disks translated along each edge (OpenAI Codex)

For each selected edge retain its .433 midpoint disk, optimizing
the trial by one scalar, and fit two .107 disks at offsets ±.54.
See side_disks.md. Exact Python replay of optimized_metric.py
gave correction above .000001186465583 and conditional upper
**.471856433441**. The reflected bridge is still informal.
Next reduce the translated disks' Cauchy error by integration
and allow larger radii. Publication pending coordinator check.

### Positive chart series (OpenAI Codex)

The .471856433441 conditional upper reached research/five-codex
in 7a9769c. See integrated_tail.md and positive_chart.md. Positivity
of the vertex-oriented inverse coefficients bounds their entire sum
by the source vertex modulus below .607. Applying the corresponding
logarithmic majorant gave strictly better derivative tails on all
119 midpoint halves and 586 previously certified translated cases,
plus nine new cases. Exact Python checks in integrated_tail.py,
side_kinks.py and positive_chart.py passed. These rely on informal
analytic hypotheses. Next price the enlarged supports with this
majorant. Publication pending coordinator verification.

### Independent translated radii (OpenAI Codex)

The positive chart estimate was committed in 1dfdf3f. Exact
adaptive_disks.py arithmetic with the integrated Cauchy estimate
gave correction above .000001308906178 and conditional upper
**.471856375667**. See integrated_tail.md. Analytic assumptions
unchanged, no Lean claim. Next test the exact metric energy for
translated trials with the positive coefficient estimate.
Publication pending coordinator check.

### Positive majorant and true metric on both side disks (OpenAI Codex)

Adaptive pricing reached 4f74275. The positive inverse coefficient
estimate now permits radius .144 at every translated center.
side_metric.py and side_metric.md give correction above
.000001590118081 by exact Python and a conditional upper of
**.471856242977**. The reflected chart argument remains informal.
Next price interior gaps after selection. Publication pending
coordinator verification.

### Prefix subtraction (OpenAI Codex)

The side metric reached 119365a. positive_residual.md gives an
informal monotonicity argument for subtracting the first 102 known
logarithmic terms before applying the global inverse majorant.
positive_residual.py verified a remaining bound less than .115
times the previous one on all 119 active halves. Next test the
remaining space near the corners. Publication pending coordinator
verification.

### Interior gaps after edge selection (OpenAI Codex)

Prefix subtraction reached 53feac3. gap_disks.md describes how to
put one additional interior disk on each active tile incident to
a selected edge. gap_checks.py passed 714 directional comparisons
and 16 metric identities. Exact gap_disks.py arithmetic gave credit
on 453 such tiles and a conditional upper of **.471856240897**.
No new Lean claim. Next combine terminal edge disks and the
smaller tail estimate. Publication pending coordinator verification.

### Terminal supports (OpenAI Codex)

The gap disks reached 35735e6. Exact corner_disks.py arithmetic
gave correction above .000001594628711. log_cap.py retains the
cubic Taylor terms in the regular-value comparison for a
conditional upper of **.471856240817**. See corner_disks.md.
No Lean or unconditional assertion. Next exploit three vertex
rays in every active tile. Publication pending coordinator check.

### Anisotropic angular identity (OpenAI Codex)

Terminal supports reached 87b6f9d. The new angular_tensor.md
lemma shows that the integrated squared complex gradient of an
interior Poisson trial depends only on frequency one. This improves
the tensor cap to (3C+1/C)/4 on full disks. angular_tensor.py
passed 961 exact ordered mode pairs and checked a uniform factor
above 1.0005414 on the active tile credits. The general identity
is informal. Next combine this improvement with the extra interior
supports. Publication pending coordinator verification.

### Extra vertex rays and signed gain (OpenAI Codex)

The angular identity reached ff65176. Three extra supports on each
of 672 active tiles add more than .000000003060075 independently
of the selection. A squared-derivative truncation from the positive
logarithmic series improves the direct gain by more than
.000000000227436. Exact Python checks in interior_rays.py,
precision_direct.py and combined_cap.py give a conditional upper
of **.471856239265**. See precision_direct.md for the additive
accounting and inherited assumptions. No new Lean result.
Next sharpen interior anisotropic tests mode by mode and revisit
the amplitude choice with the improved correction. Publication
pending coordinator verification.

### Exact disk block energy (OpenAI Codex)

The combined bound reached 43ede74. disk_blocks.md derives an exact
closed form for constant-tensor disk energies of harmonic forcing
by a tridiagonal Toeplitz system on the top polynomial coefficients.
No truncation within a retained frequency is required. An independent
Cartesian polynomial solve in disk_blocks.py agreed in 108 rational
cases. This general result is informal. Next apply it to the vertex
rays. Publication pending coordinator verification.

### Harmonic degree pricing (OpenAI Codex)

The closed disk theorem reached b5cb12c. Applying it to the 2016
ray supports by ray_blocks.py gave credit above .000000003088036
and a conditional upper of **.471856239253**. See ray_blocks.md.
The exact Python result remains conditional on informal analysis.
Next account for the actual chosen edges instead of minimizing
each tile independently. Publication pending coordinator check.

### Sparse incidence optimization (OpenAI Codex)

Ray blocks reached c633fba. edge_table.py certified 528 rounded
edge prices in edge_prices.txt, excluding interior and direct terms.
The graph has 828 incident vertices in 304 components, leaving only
four independent cycles. forest_opt.py implements exact conditioning
on those chords and a tree recurrence for nonlinear tile scores.
The exact regression passed 128 fully enumerated small comparisons.
See edge_table.md and forest_opt.md. Next compute all incident-mask
prices for the active tiles. Publication pending coordinator check.

### All incident masks (OpenAI Codex)

The forest method reached 869c225. mask_table.py produced all
1680 interior credits in mask_prices.txt. optimize_masks.py selected
522 of the 528 edges and directly certified correction above
.000001601083569 by exact integer addition. The superset relaxation
in hull_opt.py did not improve this. The conditional upper is
**.471856237664**. See mask_table.md for the six omitted indices
and full replay. No Lean claim. Next transport the correction to
new amplitudes. Publication pending coordinator check.

### Exact transport to larger amplitudes (OpenAI Codex)

The mask tables reached c6ebef7. At the larger signed amplitudes in
transport.md, exact Python checked 106 metric comparisons and
78 mixed-face contributions. The correction exceeds .000001722887335
and the gain exceeds .000011490168875. The conditional upper is
**.471856231714**. This uses a direct signed gain check at the new
amplitudes and transports the previously computed correction. The
analytic dependencies remain the reflected bridge and flux. Next
optimize the scaled amplitudes and the reference norm multiplier.

### Branch load and shape constraints (OpenAI Codex)

The first transport reached 98870be. vertex_variation.md derives
the first variation as a sum of residues at branch vertices and
shows finite-support affine perturbations cannot keep all original
unit circumradius bounds. A quantitative version bounds the integral
of the squared gradient by twice the patch area times the increase
in squared radius. Exact rational local checks passed on 6,875
radial model tests, 2,009 directions and 13,624 matrices of positive
determinant. The graph-wide deformation argument remains informal.

### Divergence-free comparison (OpenAI Codex)

hodge_transport.md derives an energy subtraction from the transport
error via disjoint compactly supported divergence-free tests.
Exact comparisons over 672 incircles and the full upper replay
passed with conditional upper **.471856231711** at the first
transported amplitudes. The angular block argument remains informal.
A scale sweep also located a different candidate. Its combined
replay is pending.

### Refined transport and finite deformations (OpenAI Codex)

The branch-load and divergence-free results reached eb40329.
transport_search.py checked the new scaled candidate exactly and
gives conditional upper **.471856231552**. shape_path.py checked
three full deformation paths over all 106 incidence patterns by
Bernstein coefficients. finite_deformation.md gives a compact
truncation with radius overhead at most ε/2 and convergence of
the direct and correction gains. This approximation is informal
and establishes no practical finite patch size for the bound.

### An eighth pair of strips (OpenAI Codex)

The optimized transport and finite approximation reached 0f900f6.
far_strip.py certifies a distant lifted pair and its rotations with
amplitude 10⁻⁶ and unchanged correction supports. Exact shape and
interaction checks give additional gain above 2×10⁻²². The exact
combined cap rounded upward is .4718562315510407637379657502,
conditional on the analytic bridge. The short rounded cap is
unchanged. This gives a method to seek closer lifts whose supports
are still disjoint in the source tessellation.

### Six closer noncrossing pairs (OpenAI Codex)

The distant strip reached d502968. closer_strip.py recovered six
closer pairs with distinct signed variations and no intersections
with old strips or with the rotated closer candidates on the
source tessellation. Exact shape and source-key comparisons passed.
Their additional direct gain exceeds 4.3×10⁻¹⁴ and does not use
the distant pair. The underlying reflected geometry remains
informal. The aggregate upper replay is pending.

The exact scalar comparison in closer_cap.py gives conditional
upper .471856231551021. It uses the previous directed cap to
bound the common base gain and adds only the closer increment
floor. The distant and closer deformations are kept separate.

### Reflected sample interlacing (OpenAI Codex)

`mirrored_shift.py` interlaces the 256 shifted samples with their
reflections, producing 508 angular rows. Its rational center
optimization passes every interval comparison at target
28037633/62500000 (= 0.448602128528) with offset
0.09764831735956282. This is an exact finite certificate for the
largest feasible target on the script's 10⁻⁹ grid: the next grid
value 448602129/10⁹ has no feasible center offset. This certifies
the sampled interpolation gate, not a new unconditional bound for
Bloch's constant. The directional two-sided curvature experiment
in `diagonal_bridge.py` returned the same pointwise value
0.4485787153979507 as the input, so it yields no improvement at
the tested point. Sweeping the directional neighborhood radius
over 1/32, 1/16, 3/32, and 1/8 reproduced that zero gain exactly.
Both analytic interpolation bridges remain informal.

Refining the exact center search to a 10⁻¹² grid gives target
44860212887/10¹¹; the next grid point 448602128871/10¹² is
infeasible. The 508-row interpolation checks pass at the refined
target with a feasible rational center offset. This improves the
finite sampled threshold by 8.7×10⁻¹⁰ over the 10⁻⁹-grid result.

An exact affine-center extension adds a horizontal shift `b·x` to
the vertical center offset `a·y`. `affine_center.py` checks 77
rational horizontal shifts in [−0.2,0.2], combining spacing
0.01 across that interval with spacing 0.001 on [−0.02,0.02].
For each feasible shift it binary-searches the vertical center on
the 10⁻¹² target grid, and every returned candidate passes the
full 508-row rational gate. None improves the best zero-horizontal
target 44860212887/10¹¹. Thus this finite two-parameter search
gives no further gain. It does not rule out other affine
coefficients or imply an analytic bound.

`affine_center_exact.py` replaces the horizontal grid by exact
Fourier–Motzkin elimination and checks feasibility for every real
horizontal and vertical affine center. Exact assertions verify the
monotonicity premises: all sample slopes are nonnegative and every
curvature width squared is at most 8. The feasible set is downward
closed in the target. At the 10⁻¹² grid point
44860212887/10¹¹, a rational center with zero horizontal coefficient
passes the full 508-row nonlinear gate; the next grid point and the
.449 ceiling have no feasible affine center. This certifies the
sampled affine gate threshold, not a theorem about Bloch's constant.

### Unequal endpoint affine optimum (OpenAI Codex)

`unequal_affine_center.py` passed the 508-arc exact replay at
**.448602291402**, with vertical offset .05361929585 and horizontal
offset zero. This adds .000000162532 to the symmetric-margin affine
optimum. Concavity of the capped endpoint function and reflection
reduce all affine competitors to vertical offsets. At .448602291403,
arcs 112 and 269 fail at the same rational split and exclude opposite
vertical half-lines. Target monotonicity gives the exact 10⁻¹² grid
optimum through .449 for these sample values, curvature caps, and
widths. `unequal_affine_center.md` gives the argument and replay command.

This is a Python-verified interpolation gate under the shifted branch's
analytic hypotheses. The next lower-bound step is to retune the
complementary angular replay at the stronger threshold and identify
cells requiring improved duals or interpolation. Lean promotion and
publication are pending.

### Complementary angular threshold diagnostic (OpenAI Codex)

The shifted result reached b3830f7. The angular replay now accepts an
explicit antipodal threshold, retaining the .44860164 default.
`angular_threshold.py` checks all 73 antipodal strip intervals at
**.448602291402**. It also checks the eight interior cells containing
the previous limiting corners (0.001, 0.05) and (33/80, 0.99999) at that
target with 67 local priced nodes. Those cells all pass. See
`angular_threshold.md` for the exact run and full replay command.

The results are conditional on the earlier analytic and geometric
arguments. Full interior coverage at .448602291402, Lean promotion,
and publication are pending.

### Sectioned complementary angular replay (OpenAI Codex)

`angular_sections.py 0 32` checks every thirty-second retained
interior rectangle, starting with the first in sorted order. These
37 rectangles are disjoint from the eight earlier frontier cells.
The exact replay with local bridges passed 33 of the 37 rectangles
at **.448602291402**. All four unresolved rectangles have t≤1/80.
Direct bridges from the t=0 antipodal edge certify two additional
rectangles. The current section check reaches 35 of 37 rectangles.
The unresolved rectangles are [1/2000, 1/1000] × [.8, .9] and
[0, 1/4000] × [0, .05], with respective lower estimates about
.448601982639 and .448602227918. These are certificate deficits.
`angular_threshold.md` records the staged verifier, its assumptions,
and the command for the resolved 35 rectangles. The old whole-cover
replay reached a two-minute execution bound. Repricing the selected
direct bridge endpoints with the stronger exact duals left both
remaining floors unchanged. A different interpolation route or new
dual records near t=0 are next options. The whole interior, Lean
promotion, and publication are pending.

### Transplanted dual at a near-antipodal corner (OpenAI Codex)

`angular_transplant.py` reconstructs the existing (.001, .5)
conditional dual at (.001, .8). The exact cell bound on
[1/2000, 1/1000] × [.8, .9] rises by more than .00000014067 to
above .448602123314. The threshold remains .448602291402 and the
section count remains 35. Nearest-record transplants left the other
frontier rectangle unchanged. This is conditional exact Python
evidence. Lean and publication are pending.

The same notes derive a quadratic interpolation formula from the
vanishing first angular derivative at t=0 in a rotating phase that
fixes the third ray. The informal formula replaces the usual linear
bridge loss with K t²(a−t)/6 when K bounds the absolute third
derivative. A certified local K and anchor search remain open.

### Complete angular section 0 of 32 (OpenAI Codex)

`python3 -B -X utf8 research-campaign/bloch/quadratic_bridge.py`
passed exact checks on the two remaining rectangles of section 0
of 32 at **.448602291402**. Parseval gives an angular third-derivative
cap and rational intervals bound the third derivative along the
rotating projection. The resulting quadratic corner bridges give
a lower estimate above .448602313023 on [1/2000, 1/1000] × [.8, .9].
A uniform bridge at a=33/4000 closes [0, 1/4000] × [0, .05], with
positive margin above 4.2739×10⁻⁵. The shorter anchor a=49/8000
fails this sufficient comparison.

Combining the new check with the 35-cell audit verifies all 37
rectangles of section 0. These add to the eight earlier frontier
rectangles and are separate from the 73 strip intervals. The
replays are conditional on the existing geometric and analytic
inputs, and the quadratic interpolation proof is informal. The
remaining 31 sections, Lean certification, and publication are pending.

### Section 1 frontier replay and third-order refinement (OpenAI Codex)

`python3 -X utf8 research-campaign/bloch/angular_sections.py 1 32`
checks the next residue class of the same exact 1,162-cell partition.
It certifies 33 of its 37 cells at the conditional threshold
.448602291402. The four weak rectangles are listed and replayed by
`section_quadratic_frontier.py`. The third-order fixed-v bridge closes
the rectangle `[3/160,1/40] × [9/10,189999/200000]` with a floor above
.44862194. A common anchor at `33/4000` closes the band
`[0,1/4000] × [1/20,1/10]`, with margin above `4.2739e-5`.

Two rectangles near `v=1` remain unresolved. Their best current floors
are about .4486022913975 and .4486022909600, each below the target.
The search tries all recorded same-v anchors up to `a=.1` and the exact
third-derivative cap; expanding the anchor range did not close them.
Reapplying the existing vertical bridge after the horizontal updates
also gave no improvement. Transplanting any of the 174 conditional duals
onto the two weak endpoint coordinates gave no stronger point bound.
These are exact rational Python comparisons for the stored inputs, but
the quadratic interpolation proof and inherited analytic hypotheses
remain informal. This section is not complete, and no new global Bloch
endpoint or Lean theorem is claimed. Next work should improve the local
point dual near `v=1` or derive a sharper endpoint transfer there.
An exploratory split into up to 8 by 16 subrectangles with exact
weighted/analytic point bounds was weaker (minimum about .44860025),
so it does not replace the frontier certificate.
Searching 95 rational anchors on the fixed-v quadratic bridge also did
not close the rightmost weak corner: the best estimate was
.44860229094599774 at `a=3/500`, with a negative margin of about
4.56e-10. The endpoint value was assembled from exact weighted,
analytic, and tangent bounds and the exact interval third-derivative
cap.

### Fourth-order near-v=1 bridge and exact dual mixtures

The fixed-rotation projection has the corrected cubic endpoint term
`|h'''(0)| ≤ (4/3) v(1−v²) P3`; it is generally nonzero. If `|h''''|≤L`
on `[0,a]`, Taylor's formula for `q(t)=(h(t)−h(0))/t²` gives
`|q'(t)| ≤ |h'''(0)|/6 + Lt/12`. Thus, for `h(0)≥A` and `h(a)≥B`,

    h(t) ≥ A + (B−A)t²/a²
           − |h'''(0)| t²(a−t)/6 − L t²(a²−t²)/24.

`section_fourth_frontier.py` implements exact rational interval Taylor
jets for both weights through order four and interval formulas for the
relative phase derivatives through order four. It computes `P4` from
the Parseval coefficient sum
`R² ((1−ρ²)⁻²−1) Σ k⁸(R/ρ)^(2k)/(k+1)²`, using `N=48` and the geometric
tail ratio `(R/ρ)²(49/48)^6`; the minimum over the four rational radii
`.78,.82,.86,.9` is used. The replay splits each of the two weak section-1
rectangles into six `v` bands and two `t` intervals, for 24 exact local
boxes. It tests 32 rational anchors per box on the first rectangle and
30 per box on the second, 744 anchor checks total. It uses stored point
prices and the exact vertical interval
interpolation for `B`, plus the exact cubic endpoint bound and fourth
derivative cap.

The replay command is `python3 -X utf8
research-campaign/bloch/section_fourth_frontier.py`. It exits 0 but does
not close the cells. The most favorable last-band floors for the first
rectangle are .4486022913532474 and .44860229131543733, respectively on
`t∈[1/2000,3/4000]` and `[3/4000,1/1000]`; both remain below
.448602291402. For the second rectangle the corresponding floors are
.4486022896052893 and .4486022891675757, with deficits about
1.80×10⁻⁹ and 2.23×10⁻⁹. On those narrow bands the fourth caps are
about .46–.56 and the cubic-at-zero caps about .00246, so the remaining
loss is dominated by the low anchor value `B`, especially for the second
rectangle. Broader `v` bands are weaker. These are Python exact-rational
interval checks, not Lean results; the underlying analytic bounds remain
informal.

`section_dual_mix.py` separately tests all 174 stored conditional duals
transplanted to each weak near-v=1 endpoint, then exact convex mixtures
of the strongest 12 pairs, all 220 equal triples among those 12, and a
tenths grid on the strongest eight.
For `(81/16000,99999/100000)`, the best individual, equal-pair and
tenths-pair values are .4486007096226343, .44860152211969756 and
.44860178165990916. For `(1/1000,99999/100000)` they are
.4486009455183925, .4486009065858065 and .44860093774892584. Each value
comes from exact `hybrid` replay after rationally merging duplicate row
indices and averaging the nonnegative antipodal multipliers. None beats
the existing point bounds. The best equal triples among the top 12 were
.4486016757267877 at the first endpoint and .44860109081380495 at the
second, also strictly below the existing exact bounds. The printed
decimals are display conversions; each optimization and comparison uses
exact fractions. A fresh LP search could not run because this
workspace lacks NumPy, SciPy, and standalone HiGHS/GLPK/CBC executables;
no packages were installed and no environment was recreated. The stored
dual-mixture replay is exact Python evidence, and both cells remain open.

### Exact dual linearity and active-support audit

For a fixed endpoint and fixed linear primal/dual system, the feasible
dual set is convex. If `y_i` are feasible dual vectors and
`α_i≥0`, `Σα_i=1`, then `y=Σα_i y_i` is feasible and its exact dual
objective satisfies

    c·y = Σ α_i(c·y_i) ≤ max_i(c·y_i).

Thus mixtures cannot beat the optimum over the entire feasible set. This
linearity statement does not apply to the numerical score returned by
`hybrid`: that verifier first groups coincident sample normals, uses a
nonlinear outward norm bound for each group, and adds a residual penalty.
Those operations can make a mixture's *verified lower bound* stronger
than each constituent's verifier bound. At the first weak endpoint the
equal-pair certificate raises the best individual transplanted score
.4486007096226343 to .44860152211969756, so claiming mixture monotonicity
for verifier scores would be false. Neither exact linearity nor these
stored finite searches prove the optimum over all feasible duals.

Run `python3 -X utf8 research-campaign/bloch/section_plain_transplants.py`.
It evaluates the 128 nearest of 1,916 stored unconditional point duals
at each weak endpoint using exact `point_lower52` arithmetic. The code
compares the resulting `Fraction` directly against the rational target;
the reported `exact margin sign` is `False` at both endpoints, while
decimals are display conversions. At `(81/16000,99999/100000)` the best is
.44832802092303564, from donor `(81/16000,189999/200000)` with 171 active
rows and 158 extra rows. At `(1/1000,99999/100000)` the best is
.4481274456939704, from donor `(3/2000,99999/100000)` with 387 active
rows and 387 extra rows. Both are far below their existing endpoint
prices, so these unconditional supports are poorly conditioned under
the transplant.

Run `python3 -X utf8 research-campaign/bloch/section_support_audit.py`.
This inspects all 174 conditional duals exactly at each endpoint.
The top-ten active-row supports at the first endpoint have empty common
intersection and union size 1,089; their mean active-row count is 154.
At the second endpoint the common intersection is one row and the union
has 889 rows; their mean active-row count is 157. The strongest source
records are `(33/4000,99999/100000)` with 147 active and 114 extra rows,
and `(1/1000,1/2)` with 165 active and 136 extra rows. Their transplanted
scores remain below .448600946. This support variation is evidence
against a single rigid active pattern, not a proof that no endpoint dual
exists.

No rational endpoint LP was run: this Python environment has no
NumPy/SciPy and no standalone LP solver, and the existing exploratory
LP scripts import NumPy. No dependencies were installed. The exact
finite support searches are completed, but the direct endpoint price
obstacle and both near-v=1 cells remain open. All reported lower-bound
values are Python-stage exact computations with decimal display; none is
a Lean-certified theorem.

### Exact local active-support reoptimization

Starting from the strongest stored conditional supports in the active-row
audit, `section_dual_rescale.py` searches a rational common scale for all
active sample-row weights while preserving their indices and extra rows.
It then searches the currently active nonnegative antipodal multipliers
over a rational grid and repeats the row-scale search. The first support
has 147 active and 114 extra rows; the second has 165 and 136. The search
checks 1,023 exact candidate scores for the first support and 243 for the
second. Positive rescaling and nonnegative lambdas preserve feasibility;
`hybrid` replays every candidate from the unchanged support source.

Run `python3 -X utf8 research-campaign/bloch/section_dual_rescale.py` for
the full bounded search, then
`python3 -X utf8 research-campaign/bloch/section_dual_rescale.py
--verify-known` for a short integrity replay. Both commands exited 0.
The integrity mode checks that source row indices and extra rows are
unchanged, multipliers are nonnegative, the replayed score is identical,
and the exact `Fraction` inequalities are strict. At
`(81/16000,99999/100000)`, scaling the source `(33/4000,99999/100000)` by
`193/200` raises its exact verifier score from the displayed
.4486007096226343 to .4486012905114687, a strict gain displayed as
5.8088883436×10⁻⁷. At `(1/1000,99999/100000)`, scale `99/100` raises the
score from .4486009455183925 to .4486010049259372, a strict gain of about
5.94075447×10⁻⁸. In both cases the selected lambda vector equals the
source vector; the searched lambda changes were not better. Exact checks
also give `old score < reoptimized score < existing endpoint bound` and
`reoptimized score < .448602291402`. Thus support reweighting improves
the certificates but does not close either cell. The printed decimal
values are only displays; the replay uses fractions and asserts the exact
inequalities. No external LP package was used and no Lean claim follows.

### Coordinate reoptimization of active rows

`python3 -X utf8 research-campaign/bloch/section_dual_coordinate.py`
starts from those rationally rescaled duals and reweights the eight
largest active rows of each support, in two coordinate passes. For each
row it tests the exact positive rational factors
`1/2,3/4,9/10,19/20,1,21/20,11/10,5/4,3/2`; row identifiers, extra-row
data, and antipodal multipliers stay fixed. The first endpoint accepts
six updates on pass one and four on pass two. Its verifier score rises
from .4486012905114687 to .44860153044137735, an exact positive gain
displayed as 2.39929909×10⁻⁷, with a target deficit about
7.60960623×10⁻⁷. The second accepts five and four updates; its score rises
from .4486010049259372 to .4486011772728823, a gain about
1.72346945×10⁻⁷ and a target deficit about 1.11412912×10⁻⁶.

This exact replay exits 0. Source row indices and extra rows are checked
unchanged, all multipliers remain nonnegative, and Fraction assertions
verify `initial < result < existing endpoint bound` and `result < target`
at both endpoints. The output decimals are display only. The reweighted
supports strengthen the endpoint prices but still do not close either
weak cell; no global Bloch claim is promoted.

The parameterized extension
`python3 -X utf8 research-campaign/bloch/section_dual_coordinate.py
--rows 16 --passes 4` was also replayed (exit 0). It searches more
coordinates but is a mixed result relative to the 8x2 run: exact `Fraction`
subtraction of the two replayed gains gives a negative change at endpoint 1
(displayed as −1.3259214270692617×10⁻⁸) and a positive change at endpoint 2
(displayed as +1.6397867169726742×10⁻⁷). Both candidates still satisfy the
exact strict inequalities `score < endpoint bound` and `score < target`.
Thus the larger coordinate pass is not a uniform improvement and does not
close either endpoint. Raw output was retained at
`/tmp/bloch-dual-coordinate-16x4.log`; the exact comparison was replayed by
subtracting its rational gain fields from those in
`/tmp/bloch-dual-coordinate-8x2-recheck.log`.

### Joint two-row search after the coordinate frontier

`section_dual_pair_search.py` starts from the exact 8x2 coordinate candidates
and tests all 81 pairs of rational scale factors for their two largest active
rows at each endpoint. It changes only nonnegative multipliers; row indices,
extra rows, and lambda remain fixed. The exact replay exited 0. At the first
endpoint one pair improves the 8x2 score by a positive exact Fraction (shown
as 1.369399741048296×10⁻⁹), using factors `(1/2,1)`; this is a small local
improvement, and the resulting score remains strictly below both the existing
endpoint price and target. At the second endpoint none of the 81 pairs
strictly improves the 8x2 score; the exact maximum is attained at the
unchanged candidate. Its score also remains strictly below the endpoint
price and target. The script asserts nonnegative weights, unchanged support
and extras, and exact deficits. Replay command:
`python3 -X utf8 research-campaign/bloch/section_dual_pair_search.py`
(exit 0). The captured stdout is `/tmp/bloch-dual-pair.log`. These bounded
coordinate and pair searches give feasible Python-replayed certificates;
they do not establish endpoint optimality or close either weak cell.

### Sparse support augmentation from neighboring certificates

As a different route from reweighting rows already in the support,
`section_dual_add_rows.py` takes four absent base-row indices that occur
frequently among the 12 nearest stored conditional certificates. For each
index it adds that row at five exact rational multiples of its median positive
neighbor weight, replaying every resulting feasible certificate. The script
checks the new indices are absent from the support, all weights are
nonnegative, and the original extras are unchanged. Command
`python3 -X utf8 research-campaign/bloch/section_dual_add_rows.py` exited 0.

At endpoint `(81/16000,99999/100000)`, none of the 20 single-row candidates
beats the scaled starting certificate. At `(1/1000,99999/100000)`, row 382
at three quarters of its exact neighbor median
`1455413421/10000000000000000` gives a positive exact verifier-score gain
(displayed as 8.639997514005562×10⁻⁸). The resulting score remains strictly
below both the stored endpoint price and the target. Hence row augmentation
finds a small improvement at the second endpoint but closes neither weak
cell. Raw stdout: `/tmp/bloch-dual-add-rows.log`. These are exact Python
certificate replays, not a global optimality statement or Lean result.

The neighboring-row augmentation was also replayed after the wider
16x4 coordinate search using
`python3 -X utf8 research-campaign/bloch/section_dual_augmented_frontier.py
--rows 16 --passes 4` (exit 0). Across the same 20 exact added-row weights
per endpoint, neither candidate strictly improved the 16x4 starting score.
Both remain strictly below the existing endpoint bound and target. This
confirms the row-382 gain observed after 8x2 is initialization-sensitive;
it did not transfer to the 16x4 endpoint candidates. Raw output:
`/tmp/bloch-dual-aug-16x4.log`.

For this 16x4 augmentation replay the starting scores were displayed as
.4486015171821631 at endpoint 1 and .448601341251554 at endpoint 2. The
four tested absent indices at each endpoint were listed by the script; each
was tested at exactly the five factors `1/2, 3/4, 1, 5/4, 3/2` times its
exact positive median weight among the 12 nearest conditional records. All
20 exact `Fraction` candidate scores were at most the starting score at both
endpoints, so no row or factor was selected. The exact assertions also
confirmed the strict target and endpoint-price deficits for the starting
candidate and the row-search maximum.

### Greedy support expansion selected against the endpoint-price gap

`section_dual_expansion_search.py` ranks absent base rows by recurrence in the
24 nearest stored conditional duals, then tests the top 12 exact row indices
at three weights: one half, one, and three halves of each row's exact
neighbor-median multiplier. This directly searches new support rows for a
higher endpoint verifier score; it does not reweight existing coordinates.
Starting from the 16x4 candidates, it replayed 36 exact candidates per
endpoint and exited 0. The displayed starting scores were .4486015171821631
and .448601341251554. No tested row at either endpoint strictly improved its
starting score (the exact maximum gain was zero). The endpoint-price and
conjectured-target deficits remain strictly positive. Raw output:
`/tmp/bloch-dual-expansion.log`. This bounded row-selection search found no
support addition closing either weak cell; it does not establish global
optimality over all possible dual supports.

### Pairwise row-support expansion

`section_dual_pair_expand.py` tests whether two new support rows can interact
to help even when no single row improves the 16x4 frontier. It ranks absent
base rows by recurrence in the 24 nearest conditional records, takes the top
four at each endpoint, and checks every unordered pair. Each of the two new
multipliers is independently chosen from one half, one, or three halves of
its exact neighbor-median weight. This is 6 pairs times 9 factor pairs, or 54
exact candidate certificates per endpoint, evaluated sequentially.

The command `python3 -X utf8
research-campaign/bloch/section_dual_pair_expand.py` exited 0. At endpoint 1
the row ranking was `(423,22),(397,15),(12,14),(332,13)`; at endpoint 2 it
was `(396,21),(397,15),(12,14),(333,14)`, where the second coordinate is
neighbor frequency. No pair strictly improved the starting scores .4486015171821631
and .448601341251554, respectively; the exact maximum gain at each was zero.
All resulting scores remain strictly below both endpoint price and target.
Raw stdout: `/tmp/bloch-dual-pair-expand.log`. This bounded pairwise search
also finds no closing support extension; it does not rule out larger or
different supports.

### Residual-directed exact support selection

`section_dual_residual_guided.py` ranks new rows using the current fixed-point
residual rather than only the frequency of rows in neighboring supports. It
reconstructs the 16x4 candidate's integer residual exactly, computes rational
inner products with each absent base-row feature, selects the eight strongest
negative-correlation rows, and tests three rational weights around the
least-squares cancellation center. For each center the script caps the weight
at four times the exact neighbor median; tested factors are `1/2, 1, 3/2`.
Every candidate score is then replayed by `hybrid` with exact arithmetic.

`python3 -X utf8 research-campaign/bloch/section_dual_residual_guided.py`
exited 0. At `(81/16000,99999/100000)`, adding row 342 at one half of center
`3226147/625000000000000` (the neighbor median is
`3226147/2500000000000000`) gives a strictly positive exact gain, displayed
as 6.452331972745605×10⁻¹⁰. The resulting score is .4486015178273963. At
`(1/1000,99999/100000)`, row 278 at three halves of center
`6021689/625000000000000` gives a strictly positive exact gain, displayed as
5.090142260333187×10⁻⁸; the result is .4486013921529766. Both exact replay
assertions retain strict deficits to the existing endpoint price and target.
The certificates improve at both endpoints but close neither weak cell.
Raw stdout, including exact Fraction gains, is
`/tmp/bloch-dual-residual-guided.log`. This remains a bounded Python search,
not a proof of optimality or a Lean-certified result.

### Moment-preserving dual-weight exchange

`section_dual_moment_nullspace.py` forms exact rational feature vectors for
the current dual support, including total mass and the real/imaginary moments
through degree 12. Exact RREF gives a feasible exchange nullspace; each
tested direction preserves every listed moment exactly and stays
nonnegative up to its boundary step. At `(81/16000,99999/100000)`, the
support has 147 rows and the 23 constraints have rank 23, leaving a
124-dimensional nullspace. At `(1/1000,99999/100000)`, the support has 165
rows, the rank remains 23, and the nullspace dimension is 142. The script
tests up to four feasible cost-descent directions at each endpoint by
replaying the exact hybrid verifier. The exact replay exits 0; none of the
tested exchanges improves the verifier score, and both best scores remain
strictly below endpoint price and target. This is a bounded search within
the chosen moment-preserving directions, not a global optimality result.
The output now reports concise decimal and bit-length diagnostics while
retaining exact equality, positivity, and score assertions in the replay.

### Exact two-row residual-directed support exchange

`section_dual_residual_pairs.py` ranks absent rows by exact rational
residual-correlation score, forms exact positive two-variable least-squares
centers for each of the six pairs among the four strongest rows, then checks
at most 36 rational factor pairs per endpoint through `hybrid`. A first draft
accidentally used Python integer `/` for the center; it was interrupted before
its output was used. The final version constructs `Fraction` centers and
exact rational ranking scores, asserts their types, and completed both
endpoints without errors.

At `(81/16000,99999/100000)`, five of six joint centers were positive and 30
exact hybrid trials ran. The best was rows `(423,419)` at half of both centers,
with exact gain `300275771101379/1000000000000000000000000`
(about `3.00275771101379e-10`). At `(1/1000,99999/100000)`, five centers were
positive and 30 trials ran; rows `(419,138)` at half centers gave an exact
positive gain, displayed as `2.958934521088365e-8`. Both endpoints retained
strict price and target deficits. This bounded pair search improves the
starting duals but does not beat the earlier best single-row gain at endpoint
1 or close either weak cell. It is exact Python evidence, not a proof of global
optimality or a Lean theorem. Reproduce with
`python3 -X utf8 research-campaign/bloch/section_dual_residual_pairs.py`.

### Sequential exact third-row test

`section_dual_residual_third.py` reproduces the exact best two-row trial at
both weak endpoints, retains that full record, recomputes its integer residual,
and reranks absent rows by exact Fraction correlation. It tries the top four
rows at the exact one-row least-squares center and factors `1/2, 1, 3/2`, for
at most 12 exact `hybrid` replays per endpoint. Assertions preserve the pair
rows, unique support, nonnegative exact weights, lambda multipliers, extras,
the exact dual-mass increment, and strict endpoint-price/target deficits.

At `(81/16000,99999/100000)` the reproduced best pair is `(423,419)` at
half-centers, score `0.44860151748243887`; residual-ranked third rows are
`276,277,138,139`. None of the 12 trials improves the pair score. At
`(1/1000,99999/100000)` the pair `(419,138)` at half-centers scores
`0.44860137084089924`; third rows `276,277,0,1` give no improvement in 12
replays. Exact deficits remain strict at both endpoints. This is a bounded
negative exact search, not global optimality or a Lean theorem. Reproduce with
`nice -n 10 python3 -X utf8 research-campaign/bloch/section_dual_residual_third.py`.

### Reusable exact best-pair record cache

`section_dual_residual_third.py` now has optional `--export-pair-cache DIR` and
`--load-pair-cache DIR` modes; the no-argument search path is unchanged. Cache
records use canonical sorted JSON, encode `Fraction` values and tuples with
explicit tags, reject floats, and carry a SHA-256 integrity checksum. Metadata
binds the record to its endpoint, donor/scale, baseline-source digest, exact
refinement/search settings, and source-script digest. Loading checks those
fields, support/weight/lambda/extra invariants, and replays the cached pair's
exact `hybrid` score before skipping refinement and pair enumeration. The
low-cost `--self-test-cache` round trip passed, including checksum stability
and the support invariant check. No expensive search was run to populate a
pair cache. The independent joint three-row Gram search remains deferred until
a reusable pair record can be exported without competing with current long
Overfull and Hadamard computations.

### Exact pair cache provenance hardening

The optional pair cache in `section_dual_residual_third.py` now binds its metadata to SHA-256 fingerprints of the residual refinement, scoring and feature source modules, including the hybrid/augmented frontier/residual pair pipeline, bridge and angular modules, and their imported numerical support modules. It also fingerprints the two JSON data files used by the conditional and radial bounds. The small `--self-test-cache` verifies Fraction-safe deterministic round-tripping, rejects a changed dependency digest, and rejects a payload modified without updating its checksum. `py_compile` and the self-test pass. No real pair export or replay was run; the cache remains unpopulated, and the joint three-row Gram search remains deferred.

### Joint Gram search on the two unrefined scaled donors

OpenAI Codex. Reproduce with
`nice -n 15 python3 -B -X utf8 research-campaign/bloch/section_dual_joint_three.py`.
Both real scaled donor records (147 and 165 active rows) passed temporary
JSON round trips, metadata checks with 24 dependency fingerprints and
exact score replay. No refined pair cache was populated. The optional
`--load-pair-cache` path for a future refined pair remains untested.

For the four absent rows ranked by residual correlation, write F for the
matrix of integer feature columns, r for the integer residual, G for FᵀF
and b for −Fᵀr. For each of the 15 nonempty supports solve the restricted
Gram equations over the rationals when nonsingular. For a positive solution
w extended by zero, Gw ≥ b suffices for global minimality of ‖r+Fw‖² over
nonnegative four-vectors. Indeed the increment at v ≥ 0 is
‖F(v−w)‖² + 2(v−w)ᵀ(Gw−b) ≥ 0 by equality on the support.
This argument concerns only the linear residual model. The actual hybrid
score is replayed separately at every positive center and half-center.

At (81/16000,99999/100000) the ranked rows were 419,423,160,22.
The positive center counts by size were 4,5,2,0. The support 419,423,160
satisfied the optimality test. Of 22 hybrid trials only the singleton
size gave a positive best gain, 242786027026023/(5·10²³) on row 419 at
half scale. At (1/1000,99999/100000) rows 419,161,23,0 gave counts
4,5,3,0 and 24 trials. The minimizing triple 419,161,0 at half scale
improved the hybrid score by g with floor(10²⁰g) = 365988767469, while
no tested singleton or pair improved that baseline. This gives a concrete
reason to try joint directions after a stalled single-row search. Both
endpoint price and target deficits remain strict. The Python replay with
regression assertions exited 0. No Lean certification or comparison with
the previous refined scores follows from these unrefined trials.

### Ray and face search for the second donor

OpenAI Codex. Run `nice -n 15 python3 -B -X utf8 research-campaign/bloch/section_dual_joint_ray.py`.
On the same unrefined second donor let w be the positive Gram solution on
(419,161,0). All scale tuples below multiply the entries of w separately.
The exact hybrid replay exited 0 with 85 distinct scale tuples, including
the origin. For gain g over the unrefined donor write L = floor(10²⁰g).

Of 16 equal scales i/16, 1 ≤ i ≤ 16, the winner was 3/16 with
L = 12306310694992. Three successive grids independently changed each
scale by −h, 0, or h, retaining nonnegative values. For h = 1/8, 1/16,
1/32 the winners were (1/16,3/16,3/16), (0,3/16,3/16) and
(0,5/32,3/16), giving L = 12321779308355, 12328394265777 and
12721135425534 respectively. Thus the best local point drops row 419.
This explains why the earlier half/full comparisons cannot establish a
need for triples. The two surviving rows use weights from the triple solve.

Keeping just row 161 at this weight gives L = 6645411221985, and keeping
just row 0 gives L = 231220468356. Subtracting both singleton upper
bounds from the pair lower bound gives a strictly positive interaction
greater than 5844503735191/10²⁰. The pair improves the donor by about
1.2721·10⁻⁷. Every tested point stayed strictly below both the endpoint
price and target. This is bounded exact Python evidence. The global
optimum and the effect on refined donors remain open.

### Formal residual certificate

OpenAI Codex. Lean 4.37.0-rc1 checked ResidualGram.lean with warnings fatal
and the pinned compiled Mathlib. For residuals R(w)=r+Fw over finite
rational arrays, let g=FᵀR(w). If g≥0 and each w_j g_j vanishes, every
v≥0 satisfies ‖R(w)‖²+‖R(v)−R(w)‖²≤‖R(v)‖². Thus a feasible w with this
certificate minimizes the model and every minimizer has the same residual.
The proof checked with propext, Classical.choice and Quot.sound. Concrete
Gram systems and the separate hybrid score trials remain Python checks.
GitHub publication is pending after 9db1031.

### Refined pair certificates and duplicate sample rows

OpenAI Codex. The real export and reload of `section_dual_residual_third.py`
passed on both endpoints. The pairs (423,419) and (419,138) each came from
30 pair trials and retained the earlier negative 12-trial sequential result.
Their exact score floors after multiplication by 10²⁰ are 44860151748243887164
and 44860137084089921740. The two cache files together occupied 52 KiB or less.
The small recipes in `section_dual_pair_recipe.json` store 8 and 13 donor
weight ratios, pair identifiers, factors and a digest of each full payload.
Reconstruction verifies allowed changes on the largest 16 donor weights,
solves the pair Gram systems, recomputes exact scores and checks payload
digests. Both reconstructed payloads equalled the fresh exports in full.
This certifies reproducible candidates without claiming search optimality.

Run `python3 -B -X utf8 section_dual_pair_recipe.py --joint` here to reconstruct
the witnesses in a temporary directory and repeat the joint search. To
compare with a full search, use `section_dual_residual_third.py --export-pair-cache DIR`,
then `section_dual_pair_recipe.py --compare-export DIR --joint`.
In each endpoint's top four absent rows, two pairs are exact duplicates.
The first endpoint has (276,277) and (138,139), the second (276,277) and
(0,1). The two different features have strictly positive Gram determinant.
Thus the four-column model has rank two. Exactly four singletons and four
independent pairs have positive centers per endpoint. All four pairs satisfy
the model optimality conditions. Half and full centers yield no hybrid gain.

For duplicate sample rows the full tag, including sample point and direction,
is identical. In the grouped score, two weights on such a row contribute
their sum times that direction at the same point. Replacing two positive
weights with their sum preserves the grouped dictionary, row count and
all subsequent score computations. This argument concerns the grouped
hybrid score. Rounding individual terms before summation can differ in
the separate residual ranking.

`python3 -B -X utf8 section_dual_distinct.py` verified the tags and a rational
split/merge at each duplicate pair. It then ranked distinct new tags among
indices 0 through 425 after removing all active tags. The negative-correlation
pools had 271 and 275 entries. The top four were (276,138,0,298) and
(276,0,161,208). Positive nonsingular center counts by size were (4,6,4,1)
and (4,6,3,0). The former full support and the latter triple (276,0,161)
satisfied the respective model optimality tests. At scales 1/16, 3/16, 1/2
and 1, none of 112 exact hybrid trials improved either refined baseline.
The endpoint and target deficits remained strict. These bounded Python
checks exited 0. The concrete systems and score computations have no
additional Lean certification. A next direction is to reweight active rows
jointly with the new directions instead of fixing all existing coefficients.

### Joint active sample and multiplier certificates (OpenAI Codex)

On the complementary angular branch assume every even antipodal projection
is at least .448602291402, the current shifted target. The grouped second
coefficient rows can be dropped from the ideal continuous minimization.
Their aggregate normal a costs |a| and only changes the second residual
by a. The support penalty changes by at most |a| because the corresponding
coefficient lies in the unit disk. The rounded implementation still needs
a separate check. Exact deletion improved the refined pair scores by
more than 1800679643 and 269117588704 units of 10⁻²⁰, respectively.

The file section_dual_joint_hint.cpp supplies numerical coordinate proposals
for all distinct sample tags plus the three antipodal multipliers.
section_dual_joint_active.json stores the selected fixed-point weights.
Run python3 -B -X utf8 section_dual_joint_active.py for an independent
exact replay from the pair recipes. The script verifies admissible indices,
positive sample weights, nonnegative multipliers and exact grouped hybrid
scores. Only proposal generation needs g++. The supplied replay exited 0.
For v=.99999 and t=81/16000,1/1000 respectively, the trials used 194 and
190 positive sample rows. The score floors scaled by 10²⁰ are
44860219318873360761 and 44860220213091090053. They exceed the refined
pair scores by more than 6.75·10⁻⁷ and 8.31·10⁻⁷. Both target gaps are
below 10⁻⁷, but the existing analytic endpoint prices still exceed both
new scores. These are conditional exact Python certificates, with no
new Lean verification or global coverage claim.

### Near-antipodal seed and two endpoint price improvements (OpenAI Codex)

Write p for the balanced masses of the three boundary rays. Set all sample
weights to zero and λ=p. The even residual then vanishes coefficient by
coefficient since its multipliers are p_i−λ_i. The remaining odd moments
also vanish on the antipodal edge. As Σλ_i=1, before tails and rounding
the constant term equals the target. This puts the numerical search near
the scale of the small odd-moment defect.

The bare seed is weaker than both previous endpoint prices. Starting there,
perform 250 coordinate sweeps successively at each of the proposal radii
.82, .86, .90, .92 and .95, keeping the best exact replay. The C++ solver
supplies hints only. Run python3 -B -X utf8 section_dual_mass_seed.py to
check the selected records in section_dual_mass_seed.json. To regenerate
numerical proposals append --generate and an unused file path.

At v=.99999 and t=81/16000 the .92 proposal has 201 sample rows and exact
score floor 44860229139703650916 in units of 10⁻²⁰. It improves the old
endpoint price by more than 43703728710 such units. At t=1/1000 the .90
proposal has 221 rows, score floor 44860229140175928100 and improvement
greater than 1776005895 such units. The remaining gaps to .448602291402
are below 4.964·10⁻¹² and 2.408·10⁻¹³ respectively. Each is less than
one seventieth of its earlier analytic gap. Generation and separate exact
replay both exited 0. The conditional angular branch, grouped sample
support, tail and error assumptions are unchanged. These price gains do
not certify the full angular cells or a new global Bloch endpoint. No Lean
change. Next test joint curvature-aware descent near this seed.

### Curvature-aware sample replay (OpenAI Codex)

The new search starts from the mass-seeded records. It forms the
piecewise Hessian of the ellipsoid majorant at a numerical multiplier,
including the rank-one correction for eliminating that multiplier.
A regularized nonnegative quadratic subproblem uses projected coordinate
steps followed by Cholesky solves on its free variables and backtracking.
This is only a floating-point proposal heuristic. The residual starts
with exact mass cancellation and is rescaled by 10⁹ for the search.
The certificate stores sample weights and multiplier changes from the
exact balanced masses in units of 10⁻²¹.

Run python3 -B -X utf8 section_dual_curved.py for the exact checks of
the two stored witnesses. Optional --generate PATH regenerates proposals
at an unused location with section_dual_curved_hint.cpp. Both generation
and separate replay passed. The first endpoint (t=81/16000) retains 132
rows, with score floor 44860229140067781590 in units of 10⁻²⁰. The
second (t=1/1000) retains 126 rows, with floor 44860229140190094792.
At the unchanged angular assumption the remaining gaps are below
1.323·10⁻¹² and 9.91·10⁻¹⁴. Both are smaller than one hundred fiftieth
of the original analytic price gaps. These are exact conditional Python
results with the same assumptions as the mass-seeded certificates.
Neither price by itself closes its rectangle.

### Double-zero shifted cap (OpenAI Codex)

A normalized second-order Schwarz–Pick bound reduces the derivative
factor on a shifted arc by 2r/(1+r²), where r=q/b<1. See
section_double_zero.md for the informal proof and assumptions.
The exact Python function section_double_zero.verify() passed all 508
reflected arcs at target .448602291402 and threshold .448602292402,
with vertical offset 13406419303/250000000000. This is an increase
of 10⁻⁹ in the complementary angular threshold. The earlier upper
exclusion for the old curvature gate does not apply. Conditional on
the inherited shifted sampling and analytic reductions. No Lean change.

### Complete angular section 1 of 32 (OpenAI Codex)

Run python3 -B -X utf8 section_one_close.py. The combined exact Python
replay exited 0. It first rechecked all 508 shifted arcs using the
double-zero bound. The conditional angular section 1 then passed all
37 of its 37 cells at target .448602291402. The former 33 passes persist
by monotonicity. For the four residual cells, the uniform t=33/4000
anchor gives a margin above 4.2739·10⁻⁵ on the first anchor inequality.
On the next two near-antipodal rectangles, the recovered curvature-aware
certificates, repricing and third-order bridges give cell margins above
9.926·10⁻¹⁰ and 7.239·10⁻¹⁰. The final rectangle has margin above
1.964·10⁻⁵. At the two special endpoints, the dual margins over target
are greater than 9.986·10⁻¹⁰ and 9.999·10⁻¹⁰ respectively after the
threshold change. Assumptions include the shifted dichotomy and the
earlier moving-phase and zero-slope interpolation proofs. This exact
conditional subset does not establish the remaining 30 sections or a
new global Bloch endpoint. No new Lean verification. Next apply this
threshold slack and the near-antipodal seed to the remaining sections.

OpenAI Codex. DoubleZero.lean verifies the rational inequality in the
double-zero argument over any linearly ordered field, including the
denominator signs. The standalone Lean 4.37.0-rc1 replay passed with
warnings fatal and only propext, Classical.choice and Quot.sound.
The complex analytic reduction is informal. The section-one Python
certificate was published at 37c176e. This Lean file is pending.

### Shifted derivative disk (OpenAI Codex)

section_derivative_disk.md derives a quadratic bound retaining the
center and radius of the normalized derivative disk simultaneously.
The informal analytic argument includes the complex square completion.
Run python3 -B -X utf8 section_derivative_disk.py to replay all 508
arc checks. The exact test passed at target .448602291402, antipodal
threshold .448602318309 and vertical offset .05365573562691, raising
the threshold by .000000025907 above section_double_zero.py. Floating
point suggested the witness, and the fixed rational replay exited 0.
This is conditional on the existing normalization, shifted samples,
reflection and interpolation arguments. No new Lean claim. GitHub
37c176e contains the earlier double-zero gate and section-one closure.

### Angular sections 2 through 31 all pass (OpenAI Codex)

Run python3 -B -X utf8 section_cover.py. The independent combined replay
exited 0 at L=.448602291402. It verified all 508 shifted arcs at
A=.448602318309 and covered all 1,088 remaining angular cells. At the
weaker .448602292402 hypothesis the ordinary point tests, conditional
repricing, grouped sample rows and two bridge rounds left successively
175, 135, 132, 39 and 17 residual cells. The first exploratory run
stopped at that last deficit. Rechecking those 17 with A and then
minimizing the cubic lower estimate over each surviving slice closes
all of them, including 14 by the cubic estimate. The old strip shortcut
was disabled throughout this 1,088-cell verification. No Lean claim.
The remaining checks in lower_angular_complete.py separately handle the
strip and earlier sections. GitHub status pending after 43faf9e.

### Direct cubic coefficient bound (OpenAI Codex)

The exact rational supports in coefficient_three.json show that the
coefficient of z³ in a normalized Bloch derivative has modulus at most
3.288068115464. This independently suffices for the earlier 3.2888
input. Rotate to make the coefficient real and nonnegative, average
over cube roots and conjugate reflection, then apply the derivative
envelope at 32 points with nonnegative weights. See coefficient_three.md
for Cauchy's majorant and the tail calculation. Floating support exchange
via coefficient_three_hint.cpp first found 44 rows giving 3.288320643232.
Continuing to convergence of the numerical proposal gave the smaller
32-row certificate. python3 -B -X utf8 coefficient_three.py exited 0
on its independent exact replay. The analytic symmetrization and Cauchy
bound are informal. No new Lean theorem is claimed.

### Complete conditional angular and shifted comparison (OpenAI Codex)

The two branches now both reach target **.448602291402** under the
analytic reductions itemized in lower_angular_complete.md. For the same
normalized map, either some antipodal projection is ≤.448602318309
and all 508 shifted arcs pass, or all antipodal projections exceed
that threshold and the balanced-triple computation covers every cell.

The 1,512 retained cells split into 350 in the antipodal strip and
1,162 interior cells. The 73 strip intervals were independently
rechecked even at .448602292402 to support section 1. Sections 0 and
1 passed with 37 cells each. Sections 2 through 31 passed all 1,088
others. The old frontier-only checks are superseded by this coverage.

Use python3 -B -X utf8 lower_angular_complete.py to replay the complete
comparison. During this investigation the equivalent pieces ran
separately. section_cover.py exited 0, lower_angular_complete.py
--part earlier exited 0, lower_angular_complete.py --part strip
exited 0, and the added independent coefficient_three.py test exited 0.
The fixed rational replays alone do not certify the complex analysis,
the normalization and geometric arguments, or a Lean Guaranteed theorem.
The original strict gates and historical source files remain intact.
Next bound the common attainable increase of the target in both branches,
and promote the interpolation and analytic reductions separately.

OpenAI Codex. Standalone DerivativeDisk.lean now verifies quadratic_cap
and derivative_disk_cap. After clearing denominators and multiplying
by the positive leading coefficient, the gap is the determinant times
one square plus a second square. The specialized conclusion is the
two-variable maximum used in section_derivative_disk.md. The analytic
derivation and the interval hypotheses remain separate. Lean 4.37.0-rc1
passed with warnings fatal, only propext, Classical.choice and Quot.sound.
Pending publication after remote 37c176e.

OpenAI Codex. Following caaf203, inverse_disk.md supplies a direct
holomorphic right inverse, quantitative iteration and derivative bound
from either radial inequality, and a compactness proof reducing center
selection to the tested triples. A fixed quadratic radical on the
principal branch avoids any need for local inverse gluing. Exact
python3 -B inverse_disk.py passed, including the uniform denominator
bound .921 and 5,976 discriminant examples. The analytic proof is on
paper only. The .448602291402 lower endpoint remains conditional on the
angular, curvature and shifted estimates. Next audit their uniform
error bounds and optimize the joint threshold. Pending publication.

OpenAI Codex. python3 -B inverse_split.py passed an exact shifted
target .448602335353 at the previous antipodal threshold .448602318309
and offset .05365573562691. This raises the shifted target by
.000000043951, enough to overtake that threshold. Arcs 112, 141,
269 and 492 each have their imaginary-coordinate range split into
16 closed pieces with common endpoints. The maximum of the 16
section_derivative_disk.cap bounds controls the whole arc by union,
so the existing unequal endpoint interpolation applies without new
sample duals. The other 504 arcs are unchanged. The next grid value
.448602335354 failed this fixed test. Thresholds .44860233 and
.44860235 failed at the old target with the same offset. These are
test failures only, not upper bounds on the function class. No new
global endpoint follows. The complementary angular tests still need
repricing throughout and cannot exceed the chosen threshold by the
antipodal-edge estimate alone. The full conditional comparison remains
.448602291402. No new Lean run. Pending publication after caaf203.

OpenAI Codex. Following publication of inverse_split.py at GitHub
85f5ecc, inverse_hermite.md gives the reflected cubic interpolant
with a double node at zero and derives a fourth derivative bound.
Exact python3 -B inverse_hermite.py passed all 20 comparisons at
a=33/4000 against the older cubic loss. The direction reversal
requires uniformity in rotation and reflection of the normalized
class. The pointwise fourth derivative argument is informal.
A further two-edge bound in that note factors t² out of the vertical
curvature for interpolation to v=1. The joint cover at .448602318309
is under test. The previous conditional .448602291402 remains in
force pending that check. No new Lean result. Publication pending.

OpenAI Codex. The joint conditional lower endpoint increases from
.448602291402 to .448602318309. The exact shifted check passed all
508 arcs at this common antipodal threshold and target. The exact
angular replay passed the 73 strip intervals plus 1,152 interior
cells, leaving ten unhandled by that test alone. All ten have
t≤3/40. Independently, inverse_band.py passed a single-anchor
comparison over the entire band 0≤t≤3/40 and 0≤v≤1 at any matching
antipodal threshold up to .449391691068. This uses reflection in
both variables, and covers 284 cells including all ten residuals.
See inverse_angular.md and inverse_hermite.md for the assumptions.
The exact pieces ran separately and a single combined replay via
python3 -B inverse_angular.py is underway. No new Lean theorem.
Next sharpen the shifted curvature bounds on the four tight arcs.
Publication pending.

OpenAI Codex. The single combined command python3 -B inverse_angular.py
at 786cdfd has now exited 0, confirming the conditional .448602318309
comparison. An independent weighted Hardy curvature method chooses
all higher multiplier coefficients by two complex moments and uses
the |a₂| bound at degree two. Exact Python tests of inverse_hardy.py
give uniform caps 4.3734 on arcs 112 and 141 and 2.2024 on arcs 269
and 492, each with 64 rational subdivisions. The analytic argument
in inverse_hardy.md is informal. No new Lean statement.

OpenAI Codex. Exact inverse_center.py search with these 64-piece
caps passed all 508 arcs at common target and antipodal threshold
.448602319615 with offset .0536560154153. The replay now pins this
output pair. The complementary angular check remains pending at
this higher value. Publication pending.

OpenAI Codex. The matching angular replay via python3 -B
inverse_hardy_cover.py passed at .448602319615. It checks the band,
the 73 strip intervals, and the other 904 interior cells. Of these
904, successive unresolved counts are 13, 11, 7, 5 and 0. Together
with the 508 shifted arc checks, this raises the joint conditional
lower endpoint to .448602319615. This is exact Python arithmetic
under the informal hypotheses in inverse_hardy.md, without a Lean
endpoint claim. Next use stationarity at the chosen antipodal
minimum to improve the shifted sample prices. Publication pending.

OpenAI Codex. The joint conditional lower endpoint has advanced
from .448602319615 to .44862. The shifted branch now chooses a
minimum of the antipodal projection and uses its derivative equality
as a signed dual constraint. Optimizing the existing dual supports
with that constraint gave two new witnesses, for samples 54 and 246.
The exact replay python3 -B inverse_stationary_gate.py passed a chain
of 30 arcs using 27 original sample positions, including the two
repriced positions. It uses offset .045 and the original quadrant
curvature and unequal-endpoint tests. Longer interpolation arcs skip
weak samples. The prior point prices alone failed on 66 of the 508
short arcs at offset .045 and target .44862. The new multipliers were
suggested numerically and stored in inverse_stationary_gate.json.

The complementary branch via python3 -B inverse_stationary_cover.py
passed the single-anchor band, the strip via moving interpolation and
the 904 other interior cells. Residual counts were 23, 21, 7, 5 and
0. Both scripts exited 0. See inverse_stationary.md for the informal
deduction and strict distinction from Lean certification. Next test
the ceiling of the sparse chain and reoptimize the adjacent samples.
Publication pending.

OpenAI Codex. For the 30 arcs in inverse_stationary_gate.py and the
same sample witnesses, inverse_chain.py confirms a common shifted
level .448620279150 at offset .0454686015842. At .448620279151
arcs 8 and 15 fail there with opposite monotonicity in the offset,
excluding every vertical offset up through target .449 in this fixed
test. This does not bound other arc choices or Bloch's constant.
Four more stationary duals allow changing the chain and exceeding
that gate. Exact inverse_bridge.py shifted checks pass .44864 at
offset .04 using 21 source positions, five of them repriced.
Angular replay at this level is pending. No new Lean theorem.

OpenAI Codex. The combined command python3 -B inverse_bridge.py
exited 0. The shifted branch passed on the second 30-arc chain
and the complementary branch passed the reflected band, strip and
904 interior cells, with counts 23,21,7,5,0. The joint conditional
endpoint is now .44864. The argument in inverse_stationary.md is
informal and no new Lean claim is made. Next expand the pool of
dual supports for the limiting directions. Publication pending.

OpenAI Codex. Recovered and verified inverse_extended.py at .448705
for the shifted branch alone. The 26-arc comparison uses a larger
support pool and the signed angular multiplier. Exact reconstruction
from inverse_support.json passed at offset .036. See inverse_extended.md.
At this level the previous complementary strip comparison left two
intervals at t≥31/80. The prior joint conditional .44864 is unchanged.
No Lean claim. Next reprice the upper rim using new dual rows.
Publication pending following local commit 2d36328.

OpenAI Codex. The joint conditional endpoint is now .448705.
The combined angular replay python3 -B inverse_rim.py exited 0.
Both previous residual strip intervals are covered by one larger
rectangle using two new angular prices at v=.95. This rectangle
alone works through .44916. The remaining 904 interior cells outside
the band passed with unresolved counts 29,28,10,5,0. The shifted
branch uses inverse_extended.py at the same endpoint. Exact Python
comparisons and informal analytic deduction only. Next seek new
derivative disk constraints at the near-binding shifted samples.
Publication pending.

OpenAI Codex. The shifted branch alone reaches .4492 using 22 arcs
and 13 replacement prices at offset .018. Exact inverse_scatter.py
verification passed. See inverse_scatter.md. Numerical proposals
add new derivative disk constraints where the approximate primal
optimizer violates the derivative envelope. A separate real-even
direct projection search on the same lattice stalled at .44855659,
short of even the prior joint result. The .4492 angular run leaves
four strip intervals after inverse_stationary_cover.strip.
The joint conditional endpoint remains .448705 pending additional
comparisons. No Lean certification. Publication pending.

OpenAI Codex. The joint conditional endpoint reaches .4492 by the
exchange method. Exact interior and strip checks left 10 and 4
residual cells respectively. Three balanced-triple prices at v=.95
now cover [3/8,17/40] × [.95,1], containing all 14. The independent
rim_test passed. See inverse_scatter.md for details. The complete
standalone rerun in inverse_arc.py is in progress. No new Lean result.
Next increase the shifted and band thresholds and shorten the angular
verification. Publication pending.

OpenAI Codex. Recovered checkpoint 44f92ea and reran both complete
arithmetic branches via python3 -B inverse_scatter.py and
python3 -B inverse_arc.py. Both exited zero at .4492. The 904
non-band interior cells left 157,155,45,17,10 on successive passes,
with all final cells and the four strip residuals covered by the
exchange rectangle. The recovered inverse_tilt.md now derives both
signs of endpoint tilt. Exact python3 -B inverse_tilt.py checked
13 zero-tilt prices against the earlier independent evaluation and
2,574 coefficient identities. The interpolation argument is informal.
No new endpoint or Lean claim. Next test tilted reach and a stronger
single band anchor. Publication pending.

OpenAI Codex. inverse_anchor.py improves the reflected band t≤3/40
for every v using a new single witness. The target cutoff on the
trillionth grid is now .452546653705 by exact arithmetic for the
fixed witness. The next trillionth fails the same sufficient test.
This is a band-only estimate under the earlier analytic assumptions.
See inverse_anchor.md. A separate trial via inverse_tilt_hint.py with
13 old supports at γ=0, ±.01, ±.05 found no uniform tilted gain.
No Lean result. Next continue shifted disk separation and reprice
the complementary angular cells. Publication pending.

OpenAI Codex. inverse_reflow.py passed the shifted branch at .4495
and offset .026 via 22 arcs and 12 refined derivative disk duals.
Exact arithmetic only, conditional analytic deduction. The angular
branch at this level is being checked. The complete conditional
endpoint remains .4492. Next reprice any residual angular cells.
No new Lean certification. Publication pending.

OpenAI Codex. The shifted projection passes at 9/20 with offset
.025 and target center .126i. See inverse_bisect.md. Added index
35 and its reflection (.4497), used eight subintervals of each of
24 arcs for the coupled derivative estimate (.4498), then refined
one more dual at 246 (.450). Exact Python checks passed for all
three shifted tests, including failure controls on the last two.
These comparisons have informal analytic assumptions. No Lean
certification. Joint angular replays at .4495 and .4497 are in
progress. Publication pending after 85f5ecc.

OpenAI Codex. Joint conditional bound .4495. Exact Python replays
of inverse_reflow.py and inverse_closure.py passed. The 904 angular
cells outside the reflected band and strip yielded 302,301,133,34,31
residuals in successive passes. All 31 and the 13 outstanding strip
intervals lie in the verified rectangle [3/40,17/40] × [.95,1].
See inverse_closure.md. Analytic reductions remain informal, no
Lean endpoint claim. The .4497 and .45 angular trials are underway.
Publication pending after 85f5ecc.

OpenAI Codex. inverse_moment_cap.md develops an alternative angular
curvature estimate by combining all three phases at each frequency
before applying Parseval. Exact rational replay of inverse_moment_cap.py
passed at .4497 and .45 on [7/20,17/40] × [.95,1], retaining the
earlier four exchange prices. This resolves the final three intervals
of the rim comparison at .45 with slack above .000005. The entire
rim [3/40,17/40] × [.95,1] is now available at .45. Interior cells
still under review. Informal argument, no Lean result. Publication
pending after 85f5ecc.

OpenAI Codex. Joint .4497 passed in parts. Exact Python replay of
the 24 shifted arcs, reflected band and 872 interior cells after rim
exclusions gave 15 final residuals, all contained in the rectangle
of inverse_midline.py. That script checks the missing interpolation
with inverse_moment_cap.py at .4497 and 9/20. See inverse_bisect.md.
A fresh combined run is pending. The 9/20 interior test is still
underway. Conditional analytic deduction, no Lean certification.
Publication pending after 85f5ecc.

OpenAI Codex. inverse_next.py passed .45025 in the shifted branch
at offset .026 and in the angular region [3/40,17/40] × [.95,1].
The four improved rim prices of inverse_rim_refine.json combine
with the coherent moment cap in the three final intervals. The
older curvature comparison for those prices is still too weak.
Exact Python, conditional on analytic inputs. No change to joint
endpoint or Lean status. See inverse_next.md. Publication pending.

OpenAI Codex. Joint conditional 9/20 comparison passed in parts.
Exact angular replay after band and rim exclusions left 33 strip
cells and 27 of 876 interior cells. The verified midline rectangle
covers 56 of these 60. inverse_lowline.py covers the last four
using exchanged prices at v=.9. The shifted 24-arc check was
already successful at 9/20. See inverse_quarter.md and run
python3 -B inverse_quarter_cover.py for the integrated replay,
currently underway. Analytic assumptions remain, no Lean endpoint
promotion. Next test the interior at .45025. Publication pending.

OpenAI Codex. New independent uniform bound |p′(θ)|<.5992 at R=.59,
improving the .84 cap. inverse_slope.md uses one derivative sample
at .66 and a residual Parseval bound at .84. The exact rational
calculation of inverse_slope.py is below .599199329338. Informal
analytic proof. Next apply this in the moving-rotation estimates.
No Lean result. Publication pending.

OpenAI Codex. New complex derivative supports improve the uniform
angular slope estimate from .5992 to .41681 with eight samples and
.40819 with thirteen. inverse_slope_disks.py passed both rational
checks. inverse_slope_hint.py is a numerical proposal only. See
inverse_slope_disks.md for the informal argument. The integrated
inverse_bisect.py replay at .4497 passed all 15 residual inclusions.
Integrated .45 replay continues. No Lean changes. Publication pending.

OpenAI Codex. An eleven-disk support gives p″(θ)<1.769 uniformly,
a one-sided improvement on 1.838257. Exact Python replay passed
in inverse_second.py and both prior first-derivative checks passed
unchanged with the common verifier. The discovery hints are numerical
only. See inverse_slope_disks.md. No Lean result. Publication pending.

OpenAI Codex. Integrated python3 -B inverse_quarter_cover.py passed
all shifted, interior, strip and final inclusion tests in one run.
Joint 9/20 is conditional on the earlier informal analytic arguments.
New projection interval .425607184406 < p < .677666067758 follows
from 15 derivative samples and the radial upper bound. Exact Python
checks of inverse_projection.py, inverse_second.py and both earlier
slope certificates passed. See inverse_slope_disks.md. This permits
recentring with uniform radius .12604 instead of .135. No Lean
certification. Publication pending.

OpenAI Codex. Shifted branch at .4508 and offset .020 with
the same 24 arcs and eight curvature subdivisions per arc as
inverse_bisect.md. Refine nominal indices 54,59,64,246,242,232 at
.451 by ten rounds of exchange using inverse_forward.generate.
python3 -B inverse_forward.py repriced the stored derivative witnesses
in exact arithmetic and verified the shifted target and the negative
control without the six refinements. The same data failed to reach
.4509 at offsets .015 through .025 in steps of .0001. Next refine
arcs adjacent to index 54. Joint conditional bound still .45. No
Lean claim. Publication pending after 85f5ecc.

OpenAI Codex. Shifted branch .4513, same .020 offset and 24 arcs.
inverse_repeated.py uses twelve exchange rounds on 45,54,246,128
starting with the six inverse_forward replacements. Exact Python
replayed the four new rows and rejected the earlier rows at this
level. Adding three initially weaker reflected samples instead
failed even at .4509. The angular replay at .45025 is separate.
No change to joint conditional .45. No Lean endpoint. Publication
pending after 85f5ecc.

OpenAI Codex. Both branches at .45025 passed in separate exact
Python runs. The recentered moving angular interpolation reduced
854 cells to 17 residuals, all covered using two additional rational
prices and one additional rectangle. See inverse_slope_cover.md.
Integrated python3 -B inverse_slope_finish.py replay underway.
The reflected band alone now passes .453321044186 via
inverse_anchor_cap.py. All analytic conclusions conditional, no Lean
promotion. Next address v=.9 near .4 and improve the .95 rim prices.
Publication pending after 85f5ecc.

OpenAI Codex. Shifted branch .4515 at offset .018 passed exact
Python inverse_renew.py. Sixteen exchange rounds on eight existing
rows gave the final witnesses using the unchanged set of 24 arcs.
The previous data failed at this level and offset. Joint endpoint
remains conditional .45025. No Lean change. Publication pending.

OpenAI Codex. inverse_angular_run.py passed .4505 on the two full
upper strips and one lower rectangle using two repriced witnesses.
See inverse_angular_run.md. The remaining 828 cells are being
tested independently of this comparison. Exact Python, analytic
steps informal. Publication pending after 85f5ecc.

OpenAI Codex. The integrated .45025 replay in inverse_slope_finish.py
passed including exact equality of the 17 residual cells. A new
kernel argument in inverse_kernel.md gives |p″|<2.381, |p‴|<10.697,
|p⁽⁴⁾|<56.002 and extends the reflected band alone to .456787260179.
python3 -B inverse_kernel.py passed, with the next trillionth-grid
point rejected for the fixed witness. No formal verification.
Publication pending after 85f5ecc.

OpenAI Codex. Joint conditional bound .4505, verified with
python3 -B inverse_core_finish.py. The 828 core cells left 399,
157 and 87 residuals at .4515 and only two below .4505. Both
passed with eight new corner prices. The same replay identified
the exact 30 residuals for .451. See inverse_core_finish.md.
Analytic steps informal, no Lean promotion. Publication pending.

OpenAI Codex. Joint conditional comparison .451 passed exact
Python in components. inverse_core_finish.py checked all 30
residual identities. Ran inverse_core_boxes.groups(), shifted(HIGH)
and inverse_strip_refine.check(HIGH) separately for HIGH=.451.
The old final two vertical continuations failed at .45098256
and .45096477. Coherent sample subtraction improved both above
.451001. See inverse_coherent.md for the argument and combined
replay command. Analytic inputs remain informal. No Lean claim.
Next target .4515 requires the additional 57 core cells and new
rim prices. Publication pending.

OpenAI Codex. The weighted Parseval argument for f′/(1−az)^m
gives absolute ceilings 1.818, 7.998 and 53.536 for orders two
through four and reflected band bound .456977355309. Ran both
python3 -B inverse_kernel.py and python3 -B inverse_weighted_kernel.py.
The former reproduced .456787260179. See inverse_weighted_kernel.md.
No Lean claim. Joint conditional comparison remains .451. A first
.4515 experiment using v=79/80 failed even at that line. Next
refine the prices on 39/40. Publication pending after 68f47c0.

OpenAI Codex. Recursive polynomial denominators improve the
absolute angular derivative bounds to 1.812, 7.973, 53.505.
The reflected band alone reaches .456979468291. Exact Python
inverse_schur.py passed. The orthogonality proof is informal,
see inverse_schur.md. Joint conditional endpoint .451 unchanged.
Next combine recursive weights with derivative samples.
Publication pending after f057bc0.

OpenAI Codex. Combined derivative samples and recursive weights
give −1.165 < p″ < 1.769, |p‴| < 7.549 and |p⁽⁴⁾| < 52.319.
The reflected band reaches .457041076000 in the exact Python
test inverse_schur_sample.py. See inverse_schur_sample.md.
No Lean claim. Joint comparison remains .451. The .4515 test
at 39/40 still needs smaller caps on the last two intervals.
Publication pending after 1f06808.

OpenAI Codex. All upper strips pass .4515 by a new Hermite
comparison using endpoint slope duals. Direct continuation had
failed twice. The weighted tangent stays above .000026 across
both remaining t intervals. See inverse_edge_slope.md. Ran
python3 -B inverse_edge_strip.py and python3 -B inverse_edge_slope.py.
The shifted branch already passed .4515. Pending coverage of the
87 core residuals, joint conditional endpoint remains .451.
Analytic argument informal. No Lean promotion. Publication pending
after 266211d.

OpenAI Codex. All 30 earlier interior residuals now pass .4515
with a single new price at (19/40,13/20). Before the four-round
exchange the last covering rectangle failed at .451496641647.
The lowest of the seven improved rectangles exceeds .451652.
Run python3 -B inverse_edge_core.py. The remaining 57 identities
from the full core replay still need coverage. Joint conditional
bound remains .451, no Lean update. Publication pending after
3082ae5.

OpenAI Codex. Exact Python inverse_edge_extend.py passed the
regional .451503 comparison on [3/8,17/40] × [19/20,1], without
the intermediate line. The second tangent fails at .451504.
See inverse_edge_extend.md. Analytic interpolation is informal,
no Lean claim. Joint remains .451 pending 57 core identities.
Next test midpoint tangent data. Publication pending after 9c95a03.

OpenAI Codex. The conditional regional bound on [3/8,17/40] ×
[19/20,1] reaches .451577 by exchanging tangent witnesses between
neighboring supports. Direct search at t=33/80 failed. Exact Python
inverse_edge_midpoint.py passed. See inverse_edge_midpoint.md.
No Lean promotion. Recovered all 87 interior residuals and reduced
the outstanding comparison at .4515 to eight exploratory deficits.
Next reprice the first horizontal line. GitHub checkpoint b9a7b71
contains the earlier work through 60dcc3e. Later changes pending.

OpenAI Codex. Shifted 24-arc comparison now passes .451618289
at offset .017493088 with the original renewal data. At .451618290
two opposite arcs exclude every real offset in this fixed test.
Exact Python inverse_edge_offset.py passed. See inverse_edge_offset.md.
The other branch still requires separate coverage. No Lean update.
Publication pending after b9a7b71.

OpenAI Codex. The shifted branch reaches .451634952 by proving
monotonicity of the coupled derivative disk support on the four
limiting arcs. Exact Python inverse_edge_monotone.py passed and
the old caps at this offset failed. See inverse_edge_monotone.md.
No Lean or global promotion. Next optimize arc widths or refine
the large-antipodal residuals. Publication pending after b9a7b71.

OpenAI Codex. Integrating the nonconstant support along the
four critical shifted arcs gives .4516837196 at center offset
.017827712459. The same constant caps fail all four. Exact
Python inverse_edge_integral.py passed. The variation-of-constants
proof in inverse_edge_integral.md remains informal. Next refine
the interior angular cells and upper strips. No Lean promotion.
Latest verified GitHub checkpoint b9a7b71.

OpenAI Codex. Shifted, band and upper strips pass .451577 with
the new tangent midpoints and a 12-piece transverse subdivision
for the last failed continuation. Minimum there .451577500346.
Exact Python inverse_edge_raise.py passed. The analytic steps in
inverse_edge_raise.md are informal. Interior rectangles still
needed for the same level. Publication pending after b9a7b71.

OpenAI Codex. Decoupling the small-antipodal split .4516837196
from the goal gives .451657 on shifted arcs, band and upper
strips. The final vertical interpolation allows a small dip.
Exact Python inverse_edge_split.py passed, minimum strip floor
.4516573984295152. See inverse_edge_split.md. No Lean promotion.
Next compare the interior under this stronger antipodal hypothesis.
Latest verified GitHub checkpoint b9a7b71.

OpenAI Codex. Both finite branches now pass jointly at .4515
under the hypotheses of inverse_quarter.md. The fresh run of
python3 -B inverse_edge_finish.py rebuilt 991 interior prices
and treated all 828 cells. Deficits fell from 399 to 157 to 87.
Seven rectangles covered 34 of these. Additional dual prices
and bridges left 48, 10, 8. Six new prices and one existing
upper-strip price finish the eight at a minimum .451675889465.
The same run checked the shifted 24 arcs, reflected band, strips
and Hermite tangents, including the earlier negative controls.
See inverse_edge_finish.md. The analytic argument remains informal.
This is a conditional exact Python milestone, no Lean promotion.
Next test the interior at .451657 with split .4516837196.
Last verified publication b9a7b71, newest changes pending.

OpenAI Codex. Staged conditional result at goal .451657 and
antipodal split .4516837196. The separate exact check of the
outer regions passed in inverse_edge_split.py. Using recovered
exact interior node prices, repricing all available hybrid duals
at the higher split and revisiting all 828 cells gave residuals
74, 1 and 0. See inverse_edge_joint.md. A fresh end-to-end
inverse_edge_joint.py replay started separately and is still
pending. Strongest completed single run remains .4515. No Lean
promotion. Next increase the split by repricing shifted samples.
Publication pending after b9a7b71.

OpenAI Codex. Four renewed endpoints at samples 59, 64, 128 and
246 improve the shifted branch to .4517912514 after seven exchange
rounds. Exact Python inverse_edge_hot.py passed all 24 arcs.
See inverse_edge_hot.md. No Lean promotion. Next apply the higher
split to all upper strips and the 828 interior cells. Publication
pending after b9a7b71.

OpenAI Codex. Exact Python inverse_edge_strong.py verifies the
shifted branch, band and 32 upper rectangles at .451757, with
minimum upper floor .451757330365 over [2/5,17/40] × [39/40,1].
The 828 interior cells remain separate. The .451657 joint replay
continues in parallel. No Lean promotion. Publication pending
after b9a7b71.

OpenAI Codex. Staged conditional checks now reach .451757 jointly.
After repricing recovered interior data at split .4517912514, all
828 cells were revisited and the residual counts were 100, 2,
1 and 1. A new hybrid witness at (43/80,1/4) cleared the final
rectangle above .45355232, see inverse_edge_corner.md. The outer
regions passed separately. A fresh combined inverse_edge_corner.py
run started at low priority, pending alongside the .451657 joint
run. No Lean promotion. Last confirmed publication b9a7b71.

OpenAI Codex. Convexity in the arc ordinate improves the integrated
coefficients by replacing pointwise derivative bounds with secant
comparisons at the higher ordinate. Exact inverse_edge_chord.py
passed the shifted 24 arcs at .4518063271. The new slope 1.144
replaces .86 on the two low arcs. See inverse_edge_chord.md.
The other branch remains separate. No Lean or unconditional
promotion. Publication pending after b9a7b71.

OpenAI Codex. The shifted branch, band and 32 outer rectangles
pass .451775 using split .4518063271. Exact inverse_edge_velocity.py
checked a new vertical rotation rule with minimum floor .45177733224.
This leaves the 828 interior cells separate. The analytic rule in
inverse_edge_velocity.md is informal. No Lean promotion. Publication
pending after b9a7b71.

OpenAI Codex. Integrating a positive curvature remainder on the
low arcs gives .4518079942 in the shifted branch alone. Exact
inverse_edge_quadratic.py passed including 16 ordinate subdivisions
for the second derivative. See inverse_edge_quadratic.md. No Lean.
Publication pending after b9a7b71.

OpenAI Codex. The fresh end-to-end inverse_edge_joint.py replay
has now passed .451657 at antipodal split .4516837196, including
991 reconstructed nodes, all 828 interior cells, the shifted arcs,
band and outer strips. Residual counts were 399, 157, 87, then
74, 1, 0. This is a joint conditional exact Python verification.
The .451757 comparison remains staged pending its fresh replay.
No Lean promotion. Publication pending after b9a7b71.

OpenAI Codex. Exact inverse_edge_heights.py passes shifted, band
and all 32 outer rectangles at .4518, split .4518079942. The
minimum outer floor exceeds .45180111017 using five new prices on
heights 77/80 and 79/80. See inverse_edge_heights.md. The 828
interior cells at this new level remain separate. No Lean update.
Publication pending after b9a7b71.

OpenAI Codex. Sixteen secants of the support as a function of
distance improve the shifted comparison to .4518085728. Exact
inverse_edge_spline.py passed the 24-arc chain. See
inverse_edge_spline.md. The angular branch remains separate.
No Lean promotion. Publication pending after b9a7b71.

OpenAI Codex. Staged conditional .4518 with split .4518079942.
Using recovered rational prices, all 828 cells were tested,
ten remained and one extra bridge sweep cleared all ten.
See inverse_edge_ten.md. The separately checked outer regions
are those of inverse_edge_heights.py. A fresh combined replay
of inverse_edge_ten.py is pending, alongside the earlier
.451757 replay. No Lean update. Publication pending after b9a7b71.

OpenAI Codex. Fresh inverse_edge_corner.py joint exact Python replay
passed .451757, split .4517912514, including all 828 interior cells.
The conclusion is conditional on the earlier analytic reductions.
The .4518 replay remains pending. No Lean update. Publication pending.

OpenAI Codex. Exact inverse_edge_adaptive.py passed shifted
.4518093863, improving .4518085728 by using independent support
radii on the 16 lower-arc pieces. The earlier spline check also
passed with the strengthened global maximum test. See
inverse_edge_adaptive.md. No Lean update. Publication pending.

OpenAI Codex. Exact inverse_edge_peak.py passed shifted, band and
all 32 outer rectangles for .451805 with split .4518085728.
Three new dual rows at 159/160 give a minimum outer floor above
.45180569444. See inverse_edge_peak.md. Interior work continues.
No Lean update. Publication pending.

OpenAI Codex. Exact inverse_edge_chain.py check passed shifted
.4519689174 at offset .0166944722. A reflected 32-arc chain
includes four new pairs of dual rows. See inverse_edge_chain.md.
The full comparison at this split remains open. No Lean update.
Publication pending after eb90d61.

OpenAI Codex. Staged conditional .4519 at split .4519689174.
Exact shifted, band and all 32 outer rectangles passed with
minimum rectangle floor above .45190047196. Recovered rational
interior tables passed .451805 after the .4518 sweep and .452
after three further sweeps with 4, 15 and 13 residual cells.
See inverse_edge_five.md and inverse_edge_full32.md. The fresh
joint replay is pending. No Lean update. Publication pending
after 8611fc1.

OpenAI Codex. Fresh inverse_edge_ten.py joint exact Python replay
passed .4518 at split .4518079942. Reusing the recovered rational
interior table, inverse_edge_band32.py and inverse_edge_half32.py
outer checks passed .451922 and .451944 at split .4519689174.
Two new certified prices at 37/40 lift the second outer minimum
above .45194471569. A fresh full replay of the higher target
remains pending. Analytic reductions conditional, no Lean update.
GitHub publication pending after 02be511.

OpenAI Codex. Shifted comparison passes .4520197492. Exact
inverse_edge_long.py passed all 38 arcs at offset .0161766039.
See inverse_edge_long.md for the three reflected pairs. The
joint .452 remains open pending outer rectangle work. Fresh
interior replay in process. No new Lean claims. GitHub pending.

OpenAI Codex. Seven repriced shifted rows lift the exact 38-arc
check to .4520671618 at offset .0160486301. Verified by
inverse_edge_reprice.py. The earlier fixed offset missed .45205
on four arc pairs. Angular branch pending. No Lean update.
GitHub publication pending after b7e8590.

OpenAI Codex. Staged conditional .452 at split .4520671618.
Shifted, band and 32 exterior rectangles pass at this split,
with minimum rectangle floor above .45201011696 after the new
price check. The existing exact .452 interior comparison and
shared edges use the recovered rational table. Fresh replay
remains pending. See inverse_edge_452.md. No Lean update.
GitHub publication pending.

OpenAI Codex. New opposite-shift argument in inverse_edge_pair.md.
On the shifted branch test f and its conjugate reflection. A joint
dual residual rules out simultaneous failure. At .452075 exact
Python checks all 28 candidate endpoint pairs with surplus greater
than .00000461. At .45208 the same offset and test fail on 124
and 269. Explore adaptive increments or a changed offset. The
selection argument is informal, no Lean update. Publication pending.

OpenAI Codex. The shifted branch passes .452085 at offset
.0160686301 by tracking one minimizing direction in
inverse_edge_boxes.md. Exact Python passed ten unordered
arc pairs in 42 intervals. Four pairs remain at .45209.
Explore weighted residual combinations. No new Lean claim.
Publication pending.

OpenAI Codex. Weighted dual tests in inverse_edge_weighted.md
reduce the unresolved arc pairs at .45209 from four to two at
offset .0160886301. Exact Python evidence, no higher endpoint.
Both failures are on one arc and its reflection. Extra ratios
4 and 1/4 do not clear them. Next reprice rows 246 and 244.
No new Lean claim. Publication pending after 057b80a.

OpenAI Codex. Fresh regeneration of the 991 interior prices from
original inputs matched the earlier rational table exactly, with
all coordinate and value checks. Fingerprint and replay snippet in
inverse_edge_452.md. The components supporting conditional .452
now have validated inputs. Combined serial rerun still in progress.
No Lean update. GitHub publication pending after 900c6da.

OpenAI Codex. New contact obstruction in inverse_contact.md.
The first-order center terms at two nearly opposite contacts
cancel up to a cubic correction. At S=.452085 this excludes
all v≥39/40 for a failing maximizing center through .45201275.
Exact Python verified the constants. This is an informal reduction,
not a uniform interpolation price or higher joint endpoint.
No Lean update. Publication pending after 900c6da.

OpenAI Codex. Three-contact product lemma in inverse_contact_gaps.md.
Every pair of gap deficits must have product >.00558 for failure at
.452. Exact Python constants verify the corresponding narrow-region
exclusion. The uniform anchor comparison remains stronger for small
t. Informal geometry, no new endpoint or Lean promotion.
Publication pending after 356f528.

OpenAI Codex. New center-independent polynomial comparison in
inverse_contact_operator.md. At S=.452085, failure at .452
requires every pair of contact gap deficits to have product
>.008975. The signed cap on p⁽⁴⁾+p″ is below 50.438 by exact
Python. The comparison proof is informal. No Lean update.
Fresh joint replay of .452 passed with all 991 rational interior
prices, 38 shifted arcs and 32 exterior rectangles. Next tighten
the angular strip. GitHub pending after 4f79cec.

OpenAI Codex. Exact conditional .45201 component checks passed
at split .4520671618. Fresh interior, 38 shifted arcs and
32 rectangles plus two final cell updates in inverse_edge_sweep.md.
Interior alone passes .45205. At .45208 four more sweeps leave
one weak cell. Next increase the split using opposite circles
to address the two exterior panels at t≥2/5. No Lean update.
Publication pending after 4f79cec.

OpenAI Codex. At S=.452085 the new paired curvature dual in
inverse_contact_pair.md gives M<1.693 for |d|≤.01, M<1.692 for
|d|≤.009. Exact Python checks imply, via the informal contact
argument, gap deficits >.02 for failure at .452 and an exclusion
through .45201775 above height 39/40. This does not raise the
global comparison. No Lean update. Publication pending.

OpenAI Codex. Conditional .4520219 at split .452085 by combining
opposite shifted circles and repricing all 32 exterior panels.
Minimum floor above .452021905 by exact Python. The 828-cell
interior already passes .45205. Component checks used the fresh
991-price table. See inverse_edge_alt.md. Next consolidate the
two nearby antipodal multipliers at a freely chosen direction.
No Lean update. Publication pending after d75cb48.

OpenAI Codex. Conditional .45205 via a freely placed antipodal
multiplier between nearly opposite directions. Directly merging
the old dual without exchange failed. Reoptimizing ten rows
at the new directions raises the full exterior minimum above
.4520572. The 828-cell interior already passed .45205. Exact
Python component checks with the fresh 991-price table, no
Lean update. See inverse_edge_focus.md. Next target .452075
with additional heights and the two preceding t intervals.
GitHub pending after d492a83.

OpenAI Codex. Recovered interrupted zenith rows and verified
inverse_edge_zenith.py. At S=.452085 all ten panels above
height 19/20 for t in [3/10,17/40] pass .45207229 using eight
extra exact witnesses. Global comparison unchanged at conditional
.45205. Fresh 991-price regeneration running after temporary
storage reset. Next target higher interior cells and lower bands.
No Lean claim. Remote b9a7b71.

OpenAI Codex. The shifted comparison alone advances to .45209
at vertical offset .0160886301. Real averaging on reflected
diagonals and reoptimizing six support problems exclude the two
remaining self-pairs. Exact inverse_edge_real.py passed all ten
pairs in 32 intervals, with eleven real projection prices above
.4582. The old inverse_edge_weighted.py replay reproduced both
old failures. Graph-independent analytic argument informal.
Next reoptimize cross pairs 269 and 490. Remote b9a7b71.

OpenAI Codex. Shifted branch .45233 from pair-specific joint
objectives and exterior angular anchors. Exact inverse_edge_cross.py
eliminated all 55 pairs among ten weak arcs, least surplus above
.0013544. Fixed offset .0175. This improves the shifted split
only. The .45205 global bound remains conditional. Next reprice
the angular branch and address short arcs touching the real axis.
No Lean promotion. Remote b9a7b71.

OpenAI Codex. Exact inverse_edge_integrate.py advanced the shifted
branch to .452339 with offset .01747 and 55 pair exclusions.
The local curvature argument is informal. The global .45205
remains conditional. At .45234 and .0175 arcs 254 and 500 need
better witnesses. Next add joint anchors near these arcs.
No Lean change. Last confirmed remote d4f1009.

OpenAI Codex. inverse_balance.py balances arcs 124 and 254 by
integer bisection then independently checks all arcs and pairs.
Shifted comparison reaches .452339851 at offset .017457372.
All 55 pairs passed with margin above .0015125. At .45236
and offset .018 the existing anchors fail with negative margin.
Global .45205 remains conditional. No Lean change. Remote b888d10.

OpenAI Codex. A one-sided exclusion at each arc endpoint followed
by partial-arc integration raises the shifted comparison to .45275
at offset .0201. Exact inverse_clip.py passed 55 pairs with least
margin above .0013814. At .4528 and .0205 arcs 275 and 470 still
fail. The conditional global .45205 needs a better angular branch.
No Lean promotion. Last confirmed remote ba6bf60.

OpenAI Codex. inverse_clip_search.py balances endpoint exclusion
lengths and replays the full pair test at the resulting candidate.
Shifted comparison .45275855 at offset .02004666 passed all
55 pairs with minimum margin above .0013351. This is an exact
finite test of a conditional branch. The bisection is a discovery
method only. No global gain or Lean change. Remote bceb287.

inverse_clip_cells.md raises the conditional global comparison
to .45207031 using the band ceiling .452546653705 below the
shifted split. Exact component checks passed with a fresh
fingerprinted table, all 828 cells and 32 panels. Next reprice
three residuals at .4521. Last remote b153289.

Conditional global comparison .45217. Ten new dual witnesses
repair three rectangles and the bridge residual counts are
18,2,0 on all 828 cells. Exact Python checks. Next strengthen
the two limiting joined panels. Last remote d1dae9b.

Conditional global .45224453. Six new exact prices for joined
panels and 18 to zero bridge sweep. Next limiting panels at
height .9 to .95. Exact components, analytical assumptions
unchanged. Last confirmed remote b6c7e48.

The three eastern replacements raise the conditional outer
comparison to .45234945 on all 32 panels. Exact Python component
checks, analytic assumptions unchanged. The interior is being
tested separately. Last confirmed remote 632f840.

OpenAI Codex. Conditional exterior comparison .45257412. The
centered reflected band allows the full shifted split .45275855.
Combining ordinary and focused prices before interpolation gives
a standalone replay of all 32 panels by inverse_clip_sharp.py.
The exact Python minimum exceeds .452574128252. The old .45234945
interior run left three cells after bridge sweeps. Next propagate
the stronger prices into those cells. The global comparison remains
conditional at .45224453. No Lean promotion. Last confirmed remote
5c686b8.

OpenAI Codex. Conditional exterior comparison .45259336 by the
low-value curvature lemma in inverse_clip_barrier.md. Exact Python
components passed, with the prior 31 floors above .45260694 and
the new limiting floor above .452593361972. Using just the eastern
focus file loses too much at height .95, so keep all three focused
families. The interior replay remains independent. The conditional
global comparison is still .45224453. Last confirmed remote a8a3da4.

OpenAI Codex. inverse_contact_angles.py excludes minimizing contact
triples with m<.45264 in the entire exterior, using weighted
angular variance and a reflected sample ordering. Exact Python
replay passed 49 retained leaves from 21 focused sample prices,
plus the remaining 17 panel checks. The contact result cannot be
used as a uniform interpolation price. The uniform exterior
comparison remains .45259336. Global remains conditional at
.45224453 pending interior recovery. No Lean claim. Next adapt
this contact test to low interior cells. Last Bloch remote 3efecad.

OpenAI Codex. A support price on p″+p below 2.171830697223
excludes exterior minimizing contacts below .452646 in
inverse_contact_cap.py. Rational replay passed 46 retained
leaves and 17 other panels. A separate exact chord comparison
on the eastern rectangle passes .4526465 with 64 retained leaves.
Both calculations are conditional. The 991 raw nodes have been
recovered, with initial bridge sweeps still pending. Global remains
conditional .45224453. Next exploit reflection at symmetric
samples near (.418498,.95923). No Lean promotion. Last Bloch
remote 8bf3f91.

OpenAI Codex. Symmetry about the middle sampled ray reduces the
dual problem to real coefficients after a rotation. The rational
price at x=837/2000 exceeds .452662423446, and the eastern chord
test passes .45265 on 67 retained leaves in inverse_contact_real.py.
This is conditional and confined to the east. Next use further
support exchange and symmetric samples. No Lean claim. The global
comparison remains .45224453 pending interior replay. Last Bloch
remote 7e9bcc0.

OpenAI Codex. The conditional global comparison rises to .4524.
inverse_clip_global.py combines the shifted, band and 32-panel
tests with the 991-node interior replay, three stubborn repairs
and a final sweep reducing 18 residuals to zero. Exact Python
component checks recovered the earlier table fingerprint. At
.45245 one cell remains near (17/40,7/8). Next use the contact
exclusion there. The general analytic argument is informal.
Last confirmed remote 55d5d7c.

OpenAI Codex. Conditional global comparison .45265 in
inverse_contact_global.md. The exact Python component replay
passed the 32 exterior panels and 828 interior cells. The failure
of uniform interpolation on [17/40,9/20] × [7/8,9/10] is resolved
for minimizing contacts using the lower left price and the chord
bound. Keep contact estimates out of the uniform price tables.
LowBarrier.lean reached clean strict Lean axiom reports for five
auxiliary lemmas. The global argument remains informal. Next
raise the threshold by repricing symmetric eastern samples and
rechecking the other 17 panels and interior residuals. Last
confirmed Bloch remote fad7737.

OpenAI Codex. Conditional global comparison .45267 via
inverse_contact_five.md. Five symmetric samples give 90 eastern
leaves. The 991 validated prices cover 819 interior cells by
ordinary interpolation and nine by contact comparison at .452685.
The remaining seventeen exterior panels also pass .452685 as
two rectangles with nine and one contact leaves. Exact Python
component checks on the earlier validated tables. Informal
analytic argument, no new Lean result. At .452671 one eastern
box near (.3997,.957) remains unresolved. Next reprice nearby
asymmetric nodes. Last confirmed campaign remote 520a687.

OpenAI Codex. inverse_contact_two.md raises the conditional
global comparison to .45272. Two additional symmetric prices
give 56 eastern leaves. Separate western checks use ten and
one leaves. Of 828 interior cells, 815 pass by ordinary tests
and 13 pass by contact comparisons. The separate nonsymmetric
offset method achieves .452674. Exact Python component checks
with the previously reconstructed tables. No new Lean result.
At .45273 an eastern cell near (.39370,.98338) is unresolved.
Next reprice near that point. Last confirmed remote e533dd5.

OpenAI Codex. inverse_contact_north.md raises the conditional
comparison to .452725 with a new symmetric support certificate.
Python checked 93 eastern leaves and the stronger .452758
comparison on the 828 interior cells and 17 western panels
using the earlier validated prices. Informal analytic reduction.
At .452726 the east still stalls near (.39122,.98217). Next
seek simultaneous curvature bounds on nearly opposite rays.
Last confirmed campaign remote 641ab33.

OpenAI Codex. inverse_contact_crosscap.md obtains a new
curvature bound 2.044 on arcs where the perpendicular
antipodal average is at most .48. At minimizing contacts
this holds along a middle arc by the global harmonic test.
The eastern exact Python check passed 77 ordinary and 26
new leaves for conditional global .452727. At .452728 the
method stalls near (.39106,.98246). Next optimize the
joint support functional. Informal analysis only. Previous
Bloch publication f533965.

OpenAI Codex. inverse_contact_integral.md integrates the affine
curvature bound along the middle arc, raising the conditional
comparison to .452728. Exact Python checked the nine derivative
supports and 61 ordinary plus 27 integrated eastern leaves.
At .452729 a box near (.39087,.98275) remains. Next combine
this with a common bound for the other two rays. No new Lean
claim. Previous remote in campaign history includes f533965.

OpenAI Codex. inverse_contact_refine.md raises the conditional
global comparison to .4527286 after five more support exchanges
at 52/125. The exact component replay passed 61 ordinary and
32 integrated eastern leaves. The .4527287 test still leaves
a box near (.39026,.98264). Next exploit the nearly antipodal
contact pair in the midpoint estimate. No Lean promotion.
Previous confirmed Bloch remote a33fe51.

OpenAI Codex. inverse_contact_bridge.md adds the symmetric
sample 1663/4000, yielding 84 ordinary and 32 integrated
eastern leaves and a conditional global .452732. Exact Python
component checks, informal analysis. The .452733 test leaves
a box near (.38823,.96417). Next transfer these supports to
neighboring symmetric samples. Last Bloch checkpoint f6b4984.

OpenAI Codex. inverse_contact_transfer.md reuses the successful
.41575 supports for proposals at .416, .4175 and .418. Three
independent exact Python prices suffice for 46 ordinary and
six integrated leaves at conditional .452741. No Lean claim.
At .452742 the east stalls near (.38579,.98696). Next seek
a nonsymmetric support directly near that region. Previous
Bloch checkpoint e449a43.

OpenAI Codex. inverse_contact_wider.md extends the integrated
curvature argument beyond its original rectangle. Conditional
global .452743 with 41 ordinary and 14 integrated leaves.
Exact Python component checks, no Lean claim. At .452744 a box
near (.38648,.98778) remains. Next reprice the .35 sample on
the long arc. Last Bloch checkpoint a8f129c.

OpenAI Codex. inverse_contact_flank.md uses eight support
exchanges on the nonsymmetric sample (7/20,39/40). Exact Python
component checks passed 46 ordinary and 21 integrated leaves for
conditional .452744. At .452745 a box near (.38691,.98822)
remains. Next tune the auxiliary direction and curvature bound.
No new Lean claim. Previous Bloch checkpoint a8f129c.

OpenAI Codex. inverse_contact_joint.md tunes the auxiliary
direction at (7/20,39/40) and inserts a symmetric sample at
83/200. Conditional global .452745. Exact Python component
checks passed 46 ordinary and 24 integrated leaves. At .452746
the east still stalls near (.38704,.98861). Next improve the
perpendicular support functional. No Lean promotion. Last
Bloch checkpoint f813cb9.

OpenAI Codex. inverse_contact_dense.md achieves conditional
global .4527462 via nineteen conjugate pairs on the integrated
middle arc. Exact component checks covered 44 ordinary and 45
integrated eastern leaves. At .4527465 a box remains near
(.386915,.988717). Next sharpen the two outer curvature terms.
No Lean promotion. Previous confirmed Bloch remote 0ea8da1.

OpenAI Codex. inverse_contact_rotate.md rotates the sampled
triangle within the integrated comparison and keeps the sine
kernel on its constant term. Conditional global .4527465.
Exact Python component replay passed 43 ordinary and 50 rotated
leaves. A trial at .4527466 leaves a box near (.386934,.988724).
Next exploit derivative cancellation between the two outer
contacts. No Lean claim. Previous confirmed Bloch remote 8f558d9.

OpenAI Codex. inverse_contact_slope.md couples the perpendicular
slopes with the projection so the center cancels. At most one
negative kernel occurs. Exact Python component replay passed
43 ordinary and 114 integrated leaves for conditional .4527467.
The .4527468 test stalls near (.386915,.988949). Next sharpen
the negative kernel cost by pricing the lower curvature directly.
No Lean claim. Previous Bloch checkpoint a726c3f.

OpenAI Codex. inverse_contact_cancel.md gives global
curvature cap 2.1311 and pairs the positive and negative parts
of the slope kernel. Exact Python component replay passed
43 ordinary and 55 integrated leaves, conditional global
comparison .4527469. At .4527470 a box remains near
(.386975,.988986). Next reduce the slope penalty by integrating
the kernel against the contact constraint. No Lean claim.
Previous confirmed Bloch checkpoint 27d372b.

OpenAI Codex. inverse_contact_perp.md jointly prices the
outer curvatures and derivative difference with two affine
bounds. Interpolation in the unknown angular gap gives five
new midpoint leaves alongside 43 ordinary and 43 integrated.
Exact Python component replay, conditional global .452747.
The .4527471 test stalls near (.387116,.988759). Next combine
the two outer curvatures with the middle contact estimate in
a single support price. No Lean claim. Last confirmed Bloch
publication 3dbdfa4.

OpenAI Codex. inverse_contact_signed.md bounds the curvature
defect at the contacts and charges both outer displacements.
The conditional global comparison reaches .4527471. Exact
Python component replay on the prior validated eastern input
rechecked both support prices and 41 ordinary, three midpoint
and 45 integrated leaves. Depth alone failed. Next tighten
the interval at .4527472 using the signed angular cross term.
No Lean claim. Previous Bloch publication 1015d5f.

OpenAI Codex. inverse_contact_mean.md prices the exact middle
arc integral jointly with outer curvature. The conditional
global comparison reaches .4527472. Exact Python component replay
rechecked three complex support rows and 40 ordinary, five
midpoint, 39 prior integrated and five new eastern leaves.
At .4527473 a box remains near (.38707,.98874). Next rotate the
sample in the mean bound and retain the signed outer costs.
No Lean claim. Previous confirmed Bloch publication 5c285db.

OpenAI Codex. inverse_contact_tail.md extends the integral test
to (.35,.975) and rotates the zero-angle samples. The conditional
global comparison reaches .4527485. Exact Python component replay
verified all six complex mean prices and a cover with 40 ordinary,
one midpoint, 107 earlier integrated, four rotated and 94 new arc
leaves. At .452749 a box remains near (.38789,.98965). Next price
the actual sample arc jointly with both outer displacements.
No Lean claim. Previous Bloch checkpoint ef3796b.

OpenAI Codex. inverse_contact_mix.md adds a center invariant
slope and a joint functional for the two sample arcs. Exact
Python component replay with the prior validated eastern input
rechecked nine complex support rows and all three mean covers.
The latest partition adds 94 mixed leaves and reaches conditional
global .452749. At .4527495 a box remains near (.38813,.98997).
Next vary the two arc weights to match the first unresolved
sample and exploit the slope at the contact. No Lean claim.
Previous confirmed Bloch publication 52c16c4.

OpenAI Codex. inverse_contact_pairmean.md prices the antipodal
derivative and interpolates the slope term. A secant estimate
and a common tangent for both sample lengths yield conditional
global .4527495. Exact Python component replay rechecked three
complex support rows and an eastern cover including 77 new
leaves. The .45274955 test stalls near (.38805,.99005). Next
optimize the joint support profile around this angle. No Lean
claim. Previous confirmed Bloch publication 76f72bd.

OpenAI Codex. inverse_contact_profile.md uses eight angles
and 42 derivative supports per row with larger multipliers.
The conditional global comparison reaches .4527505. Exact
Python component verification on the prior eastern input
passed all eight prices and 45 ordinary, three midpoint,
18 earlier integrated, two second-arc and 15 joint leaves.
At .452751 a box remains near (.38928,.99091). Next couple
the upper bound for the perpendicular value to the lower
curvature bound and adjust the angular range. No Lean
promotion. Previous confirmed Bloch publication f6eba8c.

OpenAI Codex. inverse_contact_coupled.md retains the shared
perpendicular value to eliminate a large multiplier loss.
Conditional global comparison .4527515. Exact Python eastern
component replay checked six complex prices with 42 supports
each, the transfer and joint prices and a partition with 19
new leaves. At .452752 a box remains near (.38999,.99154).
Next relate the antipodal derivative to the perpendicular
difference and extend the angle range. No Lean promotion.
Previous confirmed Bloch publication df222f0.

OpenAI Codex. inverse_contact_shifted.md extends the joint
support grid to .076962 and raises the conditional global
comparison to .452752. Exact eastern Python component replay
rechecked eight prices and a partition with 48 ordinary, 13
earlier integrated, two second-arc and 27 coupled leaves.
At .4527525 a box remains near (.3899673,.9918606). Next
retune both the slope and middle value multipliers for this
box. No Lean claim. Previous confirmed Bloch publication e58a9bf.

## 2027-01-02 restoration

Restored the complete pre-deletion tree from commit 2bc081f0 (the union
of 3be17352 and 6966102a plus the final old Bloch commits). The strongest
global line remains the conditional comparison 0.4527525 above; no new
global bound is claimed. Current auxiliary equilateral work is ported to
BlochsConstant/Cubic.lean and .build/projects/BlochsConstant/ (scripts and
JointDistance.md). It does not replace or extend the global certificate.
