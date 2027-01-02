# Joint angular penalty on the shifted grid

The reference is commit 2bc081f, research-campaign/bloch, specifically
inverse_contact_coupled.mixed and inverse_contact_shifted.DATA. The
current main tree lacks those files. This is an independent calculation.

For adjacent nominal angles L,R let h = R-L and t = (angle-L)/h.
Let m,n be the positive mu numerators. Write e,f for the individual
absolute angle error bounds. For degree d, put r=d/2000. Integrating
the finite geometric expansion of 1/(1+x²) from 0 to r bounds
2 atan(r) between the degree seven and nine alternating sums doubled.
Take the larger distance from the nominal angle to these endpoints.

For 0 ≤ t ≤ 1 the triangle inequality bounds the weighted squared
distance to the two true angles by

    P(t) = (1-t)m(ht+e)² + tn(h(1-t)+f)².

The reference full-segment separate bound has maximum
D = max(m,n)(h+max(e,f))². The script computes P/D. Its largest
segment maximum occurs at the pair 84949,88941 microradians and lies
in [0.2499903232, 0.2499903234]. Every pair passes the strict 1/4
test. This is a comparison of maxima. A pointwise factor of four
does not follow, especially on a narrow interval.

## Certificate and use

Cubic.lean proves the polynomial identity, both subdivision identities
and the coefficient upper bound over rational numbers. For x=1-t,
y=t, the four Bernstein weights are nonnegative and sum to one.
The same algebra works over the reals, or extend the rational bound
by continuity. Python checks the data and traverses the subdivision
tree separately. Each discarded leaf has all coefficients below the
best sampled value plus tolerance. The best value never decreases.
Repeated bisection terminates because the restricted coefficients
converge uniformly to endpoint values (each is a fixed multiaffine
polynomial evaluated on triples from the shrinking interval).

For use in a box, first split at nominal nodes. Multiply the normalized
coefficients by D K/(2 times the mu denominator), assuming K ≥ 0.
Remove the old squared-distance contributions from the two endpoint
prices. Pass the remaining prices to restricted with the normalized
angle interval. It adds the affine price by degree elevation and
evaluates the symmetric multiaffine form with zero through three
arguments at the upper endpoint, the rest at the lower endpoint.
On the diagonal this form equals the cubic, so expansion gives exactly
the restricted coefficients. Use enclose's upper endpoint and retain
the smaller of this and the existing valid box bound. Keep all other
error terms. No full cover or improved Bloch constant is claimed.

Run from this directory with Lean 4.37.0-rc1 and Python 3.12

    lean -j1 Cubic.lean
    python -B joint_distance.py

## Signed displacements and a tangent certificate

Let δL and δR denote true minus nominal angle. The actual squared
distances are (ht − δL)² and (h(1−t) + δR)². For each write (z+w)²
with z ≥ 0 and w in [A,B]. Bound the cross term above by 2zB and
below by 2zA. Bound w² separately by its extrema on [A,B], including
zero when the interval contains zero. This remains valid if z+w
changes sign. The upper polynomial never exceeds P since B ≤ max(|A|,|B|).
Both polynomials use the original D for normalization.

For the upper cubic F(t) = a + bt + ct² + dt³, choose s by 48
bisections using the sign of the derivative. The identity

    F(t) − F(s) − (t−s)F′(s) = (t−s)² (c + d(t+2s))

reduces the upper certificate to four inequalities. Check that the
last factor is nonpositive at 0 and 1 and that the tangent at these
same endpoints lies below the cap. Both checks extend by affine
interpolation. No root isolation assumption is needed. Evaluating
the lower cubic at s gives a lower bound for the actual maximum.

The largest improvement in the rounded upper bound occurs on
[100914,104904] microradians, from 0.2486345679 to 0.2484895341.
The actual normalized maximum on [84949,88941] lies in
[0.2499903232,0.2499903234]. Every other upper bound is at most
0.2498259123, so the maximizing segment is unique.

## Uniform separation over the offset intervals

The generated Lean statements now start with the eight triples of
nominal microradians, mu numerators and degrees. Node.low and Node.high
compute the rational Taylor endpoints. For any offsets x,y in those
intervals, segment proves an upper bound on the normalized penalty for
every t in [0,1]. The proof uses (err−x)(err+x) ≥ 0 to bound the
square, then applies the signed expansion and tangent certificate.

For the lower bound, fix the rational bisection point s. Lean checks
hs−high(L) ≥ 0 and h(1−s)+low(R) ≥ 0. Thus both squared distances
are minimized simultaneously at x = high(L), y = low(R). Evaluating
this corner avoids separating the linear and quadratic terms at the
witness. The sample theorems give a point attaining at least the
rounded lower bound for every admissible pair of offsets.

In particular sample84949 gives at least 0.2499903232. Each of the
six belowWinner theorems proves a strict bound below this same number.
The rounded upper bounds give a separation of at least 0.0001644109
from every competing segment, even if their offsets vary independently.
This establishes uniqueness of the segment only.

The formal result is rational. For real offsets and parameters use
density and continuity on the closed boxes with rational endpoints,
keeping the same rational witness. Extend the non-strict segment caps
first to preserve the strict gap. Grid provenance and the analytic
atan remainder estimate remain external. Check the generated statements
and proofs after running joint_distance.py.
    python -B certificates.py
    lean -j1 Cubic.lean

After changing the computation, regenerate only the marked suffix
with `python -B certificates.py --write` and rerun both checks.

## Uniqueness and location inside each segment

Fix admissible offsets x,y and write P for the actual normalized penalty.
With m,n divided by the common denominator, its quadratic and cubic
coefficients are

    c = m(h² + 2hx) − 2n(h² + hy)
    d = (n − m)h².

The largest c occurs at high(L), low(R). The coefficient d is fixed.
Checking c and c+3d at this corner bounds P″/2 by −9/10 everywhere.
The Lean theorem midpoint uses the equivalent algebraic identity
with w = (t+u)/2,

    4P(w) − 2P(t) − 2P(u) = −(c+3dw)(t−u)².

Thus two distinct maximizers would have a strictly better midpoint.
This argument needs the coefficients of P itself. An upper envelope
alone would not imply uniqueness.

For location, retain the quadratic remainder in the upper envelope
tangent estimate. Its affine factor is at most −9/10 at both endpoints.
For each previously certified pair L,M and contact s this gives

    P(t) + (9/10)(t−s)² ≤ M.

Every parameter reaching L therefore lies within radius r of s,
where r is the first positive multiple of 10⁻⁶ with (9/10)r² > M−L.
The generator computes r by integer square root and Lean checks the
strict inequality. The seven radii in grid order, in millionths of t,
are 11, 11, 15, 11, 11, 15, 15.

For the winning segment, peak84949 uses s = 140744501193203/281474976710656.
In particular the maximum lies in (0.50000991, 0.50003992), strictly
to the right of center for every allowed offset pair.

The Lean peak theorems are conditional on a rational maximizer, which
need not exist. For real parameters, extend the non-strict midpoint,
sample and quadratic inequalities by continuity as above. Compactness
gives existence, and the same midpoint and radius arguments then give
uniqueness and strict localization. Together with segment separation
this gives a unique global maximizing segment and parameter for each
fixed admissible grid in this normalized model.

## Simultaneous affine prices on arbitrary boxes

For nominal endpoint prices A,B and nonnegative scale k, let

    H(t) = A + (B−A)t + k P(t),    l ≤ t ≤ r.

Use k = D K/(2 times the mu denominator) for the unnormalized
application above. Prices still refer to t = 0,1 even on a subinterval.
Write F for the signed upper cubic and G for H with P replaced by F.
For any s in [0,1], set g = G′(s). Then

    H(t) + 0.9 k (t−s)² ≤ G(s) + max(g(l−s), g(r−s)).

Indeed c+d(t+2s) is a convex combination of c and c+3d with
second weight (t+2s)/3. The Taylor identity gives the retained
square, and the sign of g selects the larger tangent endpoint.
Cubic.lean proves this in boxTangent and specializes it to the
actual offsets in priced76962 through priced100914. The upper
certificate needs no assumptions about how the contact was found.

In Python, priced_box returns (lower, upper, s). The lower bound
takes the better of two certified floors at s. Both bounds
apply to the maximum for every admissible offset pair. If G′ has
one sign, choose the maximizing endpoint so the tangent surcharge
vanishes. Otherwise bisect the decreasing derivative 48 times and
use the final midpoint. The grid checks give −2 ≤ F″/2 ≤ −0.9,
so |g| ≤ 4k/2^49 and the surcharge is at most k/2^47.

### Uniform accuracy and contact location

For one signed offset x in [a,b], put e = max(−a,b). The slack
in the left envelope before multiplying by the normalized weight is

    (1−t)(e²−x²) + 2h t(1−t)(b−x) ≤ (b−a)(2e+h/2).

Indeed e−|x| ≤ b−a and t(1−t) ≤ 1/4. For the left node use
[−high,−low]. For the right use [low,high] and replace t by 1−t.
The weighted sum E of these bounds is gapBound in Lean and gap_bound
in Python. The largest E is about 1.42935 × 10⁻¹⁰ on the final pair.
Subtracting kE from the priced upper polynomial at s gives a second
floor alongside the priced lower polynomial. Their maximum preserves
the width guarantee even when the lower polynomial is less precise.

Write V for the actual priced objective. On each segment Lean checks
E + 2⁻⁴⁷ ≤ 143/10¹². Given a feasible s with tangent surcharge at
most k/2⁴⁷, accuracy76962 through accuracy100914 prove for all
admissible rational offsets and all t in the box

    V(t) + 0.9 k (t−s)² ≤ V(s) + k (143/10¹²).

The optimized76962 through optimized100914 theorems now derive
feasibility and this inequality directly for the output of search.
The caller supplies a feasible comparison point t, which also
witnesses that the interval is nonempty.

The proof needs only a one-sided derivative estimate. For x ≤ y
in the unit interval, the slope drop of the upper cubic is

    (y−x)(−2c−3d(x+y)) ≤ 4(y−x).

The second factor is bounded using c ≥ −2 and c+3d ≥ −2 with
weights 2−x−y and x+y. The price difference cancels. Thus for
the priced derivative g the drop is at most 4k(y−x). No root
existence argument over the rationals is needed. The bracket
lemma preserves g(u) ≥ 0 ≥ g(v) and 2ⁿ(v−u) = r−l. Applying
the drop estimate on both halves at the midpoint gives
|g(s)| ≤ 2k(v−u). For n = 48 this suffices for the surcharge
bound since both endpoint distances are at most one. Endpoint
exits follow directly from the sign test. Python additionally
checks the bracket at every split and retains the r−l factor
in its midpoint derivative check.

For k > 0,
contactRadius implies |t−s| < 0.00001261 whenever V(t) ≥ V(s),
including any maximizer if attained. This is in normalized segment
coordinates. For k = 0 the value enclosure is exact and there is
no location claim. Singleton boxes also require no division.

For example, run from this directory

    from joint_distance import Q, priced_box
    print(priced_box(2, Q(1,5), Q(2,3), 0, 1, 5))

The contact is approximately 0.6000257962. The maximum lies in
[1.7999774700, 1.7999774702], compared with the separate cap
2/3 + 5(0.2499903234). The script cross-checks 126 cases by
Bernstein subdivision of the priced upper cubic, including
negative prices, endpoint contacts and degenerate intervals.


## A sharper location bound from cancellation

For k > 0 the seven sharp theorems give |t−s| < 6.36 × 10⁻¹⁰
whenever V(t) ≥ V(s) in the search box. Here s is the same
48-step contact as before. The result applies even if no rational
maximizer exists. It improves the value-only radius by a factor of
about 19,800 while leaving the absolute value enclosure unchanged.

Write F = upper − penalty and G = gapBound. The cubic terms cancel,
so F is quadratic. With f₀, fₘ, f₁ its values at 0, 1/2, 1, put

    a = 4fₘ − 3f₀ − f₁,     b = f₀ + 3f₁ − 4fₘ.

All three samples lie in [0,G], hence |a|, |b| ≤ 4G. For
m = (s+t)/2, defectChange proves the bound using the identity

    F(s) − F(t) = (s−t)((1−m)a + mb).

This avoids dividing by s−t. The factor 4 is optimal from the
three sample bounds alone, as F(z) = 4Gz(1−z) illustrates.

Let D = |s−t|. At an endpoint exit g(s)(t−s) ≤ 0 by feasibility.
At an interior exit searchCases gives |g(s)| ≤ k/2⁴⁷. Combining
the priced upper tangent with the defect change therefore gives

    V(t) − V(s) ≤ kD(4G + 2⁻⁴⁷ − 0.9D).

Each generated instance checks 4G + 2⁻⁴⁷ < 0.9 × 6.36 × 10⁻¹⁰
by rational arithmetic. Beyond or at the stated radius the right
side is strictly negative. The Python check differentiates the
original squared distances at all four offset corners and checks
the derivative signs at each feasible radius boundary for positive
scales. Lean covers the entire offset intervals.

## Gain from reoptimizing at fixed offsets

For the same 48-step contact s, the seven Lean theorems named
`regret` followed by the left angle prove, for every feasible t,

    V(t) ≤ V(s) + k · 9.10116 × 10⁻²⁰.

The offsets x and y must be the same on both sides. This answers
how much one could gain by learning the offsets and then changing
the decision. The earlier 1.43 × 10⁻¹⁰ bound still serves to enclose
the absolute value when the offsets are unknown. The new estimate
also covers k = 0, when the affine price is optimized exactly.

The common lemma `contactProfile` keeps the full distance dependence
from the cancellation argument above. For E = 4G + 2⁻⁴⁷ and C = 9/10,

    V(t) − V(s) ≤ kD(E − CD)
                = k[E²/(4C) − C(D − E/(2C))²].

Thus `contact_regret(i, scale)` can use kE²/(4C) separately for each
segment. At unit scale these bounds range from about 7.886 × 10⁻²²
on the first segment to 9.0804 × 10⁻²⁰ on the last. For a common
rational certificate, `regretSquare` first replaces E by CR with
R = 636/10¹² and then completes the square at R/2. This yields
kCR²/4 exactly. No existence assumption about a rational optimizer
is needed.

For an independent check, `check_contact` evaluates half the true
second derivative at both endpoints of [0,1] for each offset corner.
It is affine in t and bounded above by −C before scaling. With
g = V′(s), the gain for a step u is therefore at most gu − kCu².
For k > 0 the script clips g/(2kC) to [l−s,r−s] and checks that
even this quadratic maximum fits the segment budget. Clipping matters
at a boundary where an outward derivative can be arbitrarily large.
The checks use exact fractions. Lean handles all admissible offsets.

## Locating approximate maxima by repeated midpoints

Fix the offsets, prices and box as above, with k > 0. Suppose a feasible
rational t satisfies V(u) ≤ V(t) + kε for every feasible rational u.
The seven Lean theorems named `near` followed by the left angle give

    |t − s| < 319/10¹²    for ε = 1/10²⁵.

This includes any exact rational maximizer. The hypothesis is stronger
than V(t) ≥ V(s), so the earlier 636/10¹² radius still matters for
points that merely match or beat the contact. Neither statement needs
a rational maximizer to exist. For k = 0 a constant price can make
every point optimal, precluding this localization.

To see why the radius drops, write C = 9/10 and m = 2ⁿ. The lemma
`dyadicGrowth` proves for every feasible u that

    V(u) + kC(1 − 1/m)(t − u)² ≤ V(t) + mkε.

At m = 1 this is the hypothesis. Apply the bound at the feasible
midpoint v = (t + u)/2 and multiply by two. The midpoint inequality
gives 2V(v) ≥ V(t) + V(u) + kC(t − u)²/2, since the affine price
cancels. Combining these replaces m by 2m. In particular the argument
uses only rational points of the original box, even at a boundary.

Set u = s and use the regret bound V(t) − V(s) ≤ kR. For m > 1,

    (t − s)² ≤ (R + mε)m / (C(m − 1)).

Lean's `nearRadius` uses m = 256 and R = 910116/10²⁵. In Python,
`near_radius_squared` uses the segment's own R and minimizes over
dyadic m. The sign of the bound at 2m minus the bound at m is the
sign of εm(2m − 3) − R, so the first nonnegative difference ends
the search. For ε = 0 the infimum is R/C. At the displayed positive
tolerance the resulting radii range from about 3.00 × 10⁻¹¹ to
3.18 × 10⁻¹⁰. These segment-specific refinements are Python results.

The script compares the stopping rule with 31 explicit depths at
three tolerances. Independently, at each feasible radius boundary t
in the test boxes and offset corners, it evaluates the original squares
at t and t + j(s − t) using the weighted radius and j derived below. The latter improves the objective by more
than kε. The outward derivative is negative at the boundary
and concavity rules out the entire remaining tail.

## Reusing a contact across a range of prices

Keep the box [l,r], offsets and scale k fixed. Compute s once with
`priced_box` at prices A,B. For new prices A′,B′ suppose

    lo ≤ δ = (B′−A′) − (B−A) ≤ hi.

The common shift A′−A cancels from comparisons with s. Put K = 9k/10
and E = k(4 gapBound + 2⁻⁴⁷). By `contactProfile` the old gain at
distance d is at most d(E−Kd). Changing prices adds −δd on the left
and δd on the right. Thus one budget for the entire range is

    M = max(G(E−lo,s−l), G(E+hi,r−s)),
    G(a,w) = z(a−Kz).

Choose z = 0 if a ≤ 0, z = w if a > 0 and a ≥ 2Kw, and z = a/(2K)
otherwise. This handles k = 0 without division. The difference between
G and the gain polynomial at any d in [0,w] is

    K(d−z)² + (2Kz−a)(d−z).

The last product is nonnegative in each case. Lean proves this in
`gainCap` and combines the two directions in `reprice`. To apply it,
take V,W to be the original values at t,s and distribute k in the
profile inequality. The Python function `reprice_regret` returns M.
Add M to an upper bound for the **new** value at s to bound the new
maximum. The old lower bound shifted by A′−A+δs remains a lower bound.

For example, on the full 84949–88941 segment at unit scale and zero
initial prices, s is approximately 0.5000249146. For slope changes
in [−10⁻⁶,2·10⁻⁶], M < 1.112·10⁻¹². Bounding the price change alone
by its largest gain over the box would add about 10⁻⁶ to the original
regret. This comparison concerns optimization loss only. Uncertainty
in evaluating the penalty at s remains.

The script checks against the clipped quadratic from the actual
derivative at each offset corner for the endpoints and midpoint of
each test range. At zero scale it checks affine endpoint gains directly.

## Interpolating contacts across a price interval

For fixed offsets and box let f be k times the penalty and K = 9k/10.
The common price shift cancels, leaving the objective f(t) + pt.
Compute contacts s and u at slopes a and b. For 0 ≤ j ≤ 1 put

    p = (1−j)a + jb,    v = (1−j)s + ju,    d = u−s.

The theorem weighted extends the midpoint surplus to arbitrary
rational weights. For a cubic with quadratic and cubic coefficients
c and g, the exact difference f(v) − (1−j)f(s) − jf(u) equals

    −j(1−j)d² [c + g(s+u+v)].

The bracket is half the second derivative at (s+u+v)/3, a feasible
point, so it is at most −K. The midpoint result follows by specialization.

Suppose each endpoint contact has regret at most R. Multiply the two
regret inequalities for the same competitor t by 1−j and j, then add.
The weighted price terms at the contacts sum to pv + j(1−j)(b−a)d.
Subtracting the Jensen surplus gives the blendRegret inequality

    f(t) + pt − f(v) − pv ≤ R + j(1−j)[(b−a)d − Kd²].

Each generated blend theorem proves feasibility and this inequality
with R = k·910116/10²⁵. No division by k or assumption about the order
of the contacts is needed. For K > 0, completing the square gives a
uniform bound R + (b−a)²/(16K) even before computing the contacts.

The function price_interval(i,l,r,a,b,k) returns a callable. Query it
with B−A to get a contact and a regret cap without another search.
Python uses the tighter segment R from contact_regret and takes the
least cap among interpolation and the two individual repricing bounds,
retaining the corresponding contact. This also handles equal slopes and
boxes of zero width. Add the cap to an upper bound on the objective
at that contact, including A when computing absolute values.

On segment index 2 with the full box, k = 1, a = −10⁻⁶ and b = 10⁻⁶,
the uncorrected blend at zero gives v ≈ 0.500024914605 and a cap of about
2.75002·10⁻¹³. Either endpoint alone gives about 2.77848·10⁻¹³.
The comparison measures the certified loss. The check_price_interval
test covers nine weights per case at all offset corners. It differentiates
the original squares with a four-point formula exact for cubics and
bounds an interior maximum by the tangent from the left end of a
40-step derivative bracket.

## Certifying a Newton correction

At any feasible v let g be the derivative of the priced upper cubic,
E = 4k·gapBound and K = 0.9k. For the actual priced objective F,
trialProfile combines the upper tangent with the defect change to give

    F(t) − F(v) ≤ g(t−v) + E|t−v| − K(t−v)².

The exact derivative removes the bisection allowance. By trialCap take
the larger maximum of z(a−Kz) over [0,w] for (a,w) = (E−g,v−l)
and (E+g,r−v). A large outward derivative at an endpoint can therefore
certify zero regret.

From the blend s with upper derivative G, clip the Newton displacement
−G/[k(2c+6ds)] to [l−s,r−s], using the upper quadratic and cubic
coefficients c,d. Curvature makes the denominator negative for k > 0.
For the clipped displacement z, trialStep gives the derivative at s+z
as G+kz(2c+6ds+3dz). Without clipping this reduces to 3kdz², hence
the loss is at most (E+3k|d|z²)²/(4K). With clipping use the full
identity. At k = 0 the price alone selects an exact endpoint.

The corrected candidate competes with all three earlier bounds.
In the segment 2 example above the returned cap is about 4.4482·10⁻²¹.
The regression requires a midpoint cap below 10⁻¹⁸ on every segment
for this interval. This bounds optimization loss at fixed offsets,
leaving uncertainty in the objective value unchanged.

## Sharp localization from two regret certificates

Fix the offsets and divide the priced objective by its positive scale.
Let s be the search contact with regret at most R, and let t have
regret at most ε on the same box. At v = (1−j)t + js, both bounds
apply simultaneously. Multiply the bound from t by 1−j and the one
from s by j, then subtract the weighted concavity lower bound.
The objective values cancel, leaving Lean's "weightedRadius" inequality

    C j(1−j)(t−s)² ≤ (1−j)ε + jR.

For 0 < j < 1, the right side after division by j(1−j) is
ε/j + R/(1−j). Its excess over (√ε + √R)² is exactly
((1−j)√ε − j√R)² / (j(1−j)). Thus with a = √(R/C), b = √(ε/C)
the optimal weight is b/(a+b) and the radius is a+b. This constant
is sharp given only these hypotheses. On [0,a+b] use −C(z−a)²,
s = 0 and t = a+b. Both regret bounds and the distance are attained.

For the uniform R and ε above, a = 318/10¹² and b = 1/(3·10¹²).
"sharpRadius" uses j = 1/955. The seven generated "sharpNear"
theorems certify (t−s)² ≤ (955/(3·10¹²))² using rational arithmetic.
They require neither a rational maximizer nor a limiting argument.

Python's weighted_radius takes the exact square root of R/C from
the slope error formula. It rounds b upward with integer square root
and uses the enlarged tolerance Cb² consistently in both weight and
radius. At ε = 0 the limiting weight zero is a sentinel. Taking
arbitrarily small positive j gives the bound a in this case.
For ε = 10⁻²⁵ the segment radii in grid order, in units of 10⁻¹²,
are approximately 29.9337, 45.5985, 70.6398, 104.3691, 151.6096,
224.1380 and 317.9703. These improve localization of near optimizers
within the model and leave the absolute objective bounds unchanged.

## Transporting optimizer bounds between prices

For an exact optimizer s and competitor t put D = K(t−s)² and
G = F(s)−F(t), where K is the weighted concavity coefficient.
Comparing s to (1−j)s+jt gives j(1−j)D ≤ jG. If D > G ≥ 0,
choose j = (D−G)/(2D). Then (1−j)D−G = (D−G)/2 > 0,
a contradiction. Lean's exactGrowth thus handles zero shortfall
with one rational witness. It assumes the comparison inequalities,
without asserting that a rational maximizer exists.

Apply this twice to f(z)+az and f(z)+bz at their respective maximizers
s and t on the same interval. Adding cancels f and gives priceMotion

    2K(t−s)² ≤ (b−a)(t−s).

For K > 0 the displacement lies between zero and (b−a)/(2K), in
either order. The quadratic f(z) = −Kz² attains the latter endpoint
when both stationary points are feasible. The argument also works
over the reals, where continuity on the closed box gives existence.

In optimizer_window use the same segment, box, positive scale k and
fixed true offsets throughout. For each old price a supply the contact
from priced_box(i, low, high, 0, a, k)[2] paired with b−a. Here prices
are endpoint differences. Enlarge the contact by weighted_radius(i, 0)
using its first component, add the displacement interval with K = kC,
and intersect all results with the box. The derivative checks exercise
both directions at offset corners. The window bounds the true optimizer,
not the next rounded search contact.

## Comparing two computed contacts directly

The previous window targets an exact optimizer. For two computed
contacts, the following extension also covers distinct prices and
unequal shortfalls without introducing any optimizer.

Take the same strongly concave f on the same box at both prices.
Let s at slope a have regret at most Ku² and t at slope b have
regret at most Kv², with K > 0 and u,v nonnegative. Then

    min(0,(b−a)/(2K)) − u − v ≤ t−s ≤ max(0,(b−a)/(2K)) + u + v.

To prove this, orient the pair so d = t−s ≥ 0. If d ≤ u+v we are
done. Otherwise let G be the value at s minus the value at t under
price a. Comparing s with s+jd and using weighted concavity gives

    Kj(1−j)d² ≤ jG + Ku².

For u > 0 choose j = u/d and cancel j to obtain G ≥ Kd(d−2u).
At u = 0 use exactGrowth. This proves approxGrowth even if G is
negative. Applying it from the other end with v and adding cancels
the two unknown values of f, giving 2Kd(d−u−v) ≤ (b−a)d.
This is the second branch of approxMotion after cancelling d.
Reversing the pair gives the other direction.

For f(z) = −Kz² choose interior stationary points p and q ≥ p,
with a = 2Kp and b = 2Kq. Take s = p−u and t = q+v in the box.
Both shortfalls and the upper displacement bound are attained.

In Python, motion_window expects absolute regrets in priced units,
so K = scale × 9/10. Each input triple contains the old contact,
target minus old slope and old regret. Square roots of rational
squares are exact, and other roots round outward. For instance,

    from joint_distance import Q, motion_window, price_interval
    h = Q(1, 10**6)
    query = price_interval(2, 0, 1, -h, h)
    quotes = [(s, -p, loss) for p in (-h, h) for s, loss in [query(p)]]
    t, loss = query(0)
    lo, hi = motion_window(0, 1, 1, loss, quotes)
    assert lo <= t <= hi

The regression checks nine target prices per positive-scale case
on each segment against three cached quotes, for both the corrected
query and a fresh search. The guarantee concerns contacts for the
same offsets throughout. Independent changes in offsets would leave
an extra term when adding the growth inequalities.

## Changing both offsets and prices

That extra term can be computed exactly. On one segment let f and g
be the penalties at offsets (x,y) and (X,Y), both scaled by k > 0.
Keep the box fixed. Put M = km/D, N = kn/D, K = 0.9k and define

    A = b−a + N(Y²−y²) − M(X²−x²)
    B = 2h[N(Y−y) − M(X−x)].

The cubic terms cancel. Lean's offsetSecant gives the unscaled
identity which, after scaling and adding the price change, reads

    (g(t)+bt − g(s)−bs) − (f(t)+at − f(s)−as)
        = (t−s)[A+B(1−s−t)].

Keep the two regret bounds Ku² and Kv² above. Write r = u+v,
d = t−s and H = A+B(1−2s). Applying approxGrowth separately to
the two objectives gives secantMotion. For d > r it implies
2K(d−r) ≤ H−Bd. For d < −r interchange the objectives and points
to get 2K(−d−r) ≤ −H+Bd. Thus when 2K+B > 0,

    min(−r,(H−2Kr)/(2K+B)) ≤ d ≤ max(r,(H+2Kr)/(2K+B)).

Lean's solveMotion proves the upper rearrangement. Python's
offset_window intersects both bounds across quotes with known
offsets. At identical offsets the formula reduces to motion_window.
The tests prescribe stationary prices from exact cubic differences,
add outward slopes at the boundaries, and evaluate actual shortfalls
for displaced contacts. Each segment has 32 cases compared pairwise.

### Uniform drift at a fixed price

For exact optimizers take r = 0 and a = b. Let A₀ be the sum of M
and N times their respective ranges of squared offsets, and B₀ be
2h times the corresponding weighted sum of interval lengths.
Then |A| ≤ A₀ and |B| ≤ B₀. The scale cancels in

    |d| ≤ (A₀+B₀|1−2s|)/(2K−B₀).

The function offset_radius checks denominator positivity and evaluates
this bound with fractions. If the old optimum is exactly at 1/2,
the new optimum moves by less than 2.4 × 10⁻¹⁴ on every segment,
even for independent admissible offsets. The largest radius is about
2.34142 × 10⁻¹⁴ on the final segment. The midpoint hypothesis matters
because it removes the term linear in the offset widths from H.
These numerical bounds are Python checks. As before, for real
optimizers the polynomial inequalities extend by continuity.

## Exact range of optimizer locations over the offset rectangle

For the winning segment with zero prices and the full unit box,
the optimizer for every admissible offset pair lies in

    [0.500024914605045752, 0.500024914605048952].

The width before decimal rounding is about 3.19904 × 10⁻¹⁵.
This measures uncertainty from varying the offsets. No old optimizer
or contact is needed. The widest such range across the seven segments
occurs at 92933 and has width about 1.33588 × 10⁻¹².

To reproduce the two endpoint brackets use
`optimizer_hull(2, 0, 1, price=0, scale=1, bits=80)`.
For price difference a and scale k > 0 set M = m/D, N = n/D and
w = h(1−2s). The true objective derivative at s is

    a + k { M[h²(1−s)² − (x+w)²] + N[(y+w)² − h²s²] }.

Minimize this expression by choosing x farthest from −w and y
nearest to −w in their respective intervals. Reverse the choices
to maximize it. Projection onto the interval matters here. The
regression puts −w at each interval midpoint in turn and verifies
that the corresponding extremum strictly beats all four corners.

Both derivative envelopes are continuous by the square formulas.
Each drops by at least 1.8k times the step because this holds for
every fixed offset pair. Bisect each envelope separately, returning
the appropriate box endpoint if its sign never changes. For the
lower envelope, a nonnegative test means all optimizers are at or
to the right of the probe. A nonpositive test gives some optimizer
at or to its left, using offsets attaining the minimum there.
The upper envelope gives the reversed quantifiers. In particular
each clipped root is attained, even though its witnessing offsets
can change between probes. Every intermediate position is attained
as well, by continuity of the unique optimizer along the line joining
the two witnesses (compactness and uniqueness force every convergent
subsequence to have the same limit).

Lean proves the square extrema and slope inequalities in squareRange
and slopeRange, the exact expansion in shiftedTaylor, and the
one-sided comparison in slopeBarrier given negative remainder
coefficient. The real continuity argument and the numerical bisection
are external. Python uses exact fractions, with final bracket widths
at most (high−low)/2^bits, and cross-checks slopes by differentiating
the original cubic via four samples.

## One contact chosen before learning the offsets

Let F range over priced and scaled objectives with independent offsets
in the rectangle. For a fixed box I the minimax loss is

    E = inf_{s in I} sup_F [max_{t in I} F(t) - F(s)].

On segment 84949 with unit scale, zero price and the full unit box,
exact rational comparisons give

    2.5583642107 × 10⁻³⁰ < E < 2.5583642110 × 10⁻³⁰.

Run `python -B common_contact.py` for all seven segments. The columns
give the left angle, trial contact, lower and upper bounds, and gap
divided by the upper bound. Only the display uses floating point.
Use the returned fraction for the contact since rounding it to a
machine float can change the loss appreciably at this scale.

Take [L,R] from the outer ends of optimizer_hull. Every maximum
can be tested inside this smaller interval. If c,d are the quadratic
and cubic coefficients from envelope(i, False), then

    C = -k max(c+3dL, c+3dR)

bounds -F''/2 from below there. Indeed c is largest at the largest
left and smallest right offset, while d is offset independent.
At s let a,b be the attained minimum and maximum priced slopes.
With H(g,w) the maximum of gu-Cu² on [0,w], the two loss caps are

    H(-a,s-L) and H(b,R-s).

Taylor's formula gives these bounds for every F. The first cap
increases weakly and the second decreases weakly by slope monotonicity
and interval inclusion. Bisect their crossing to select s. The larger
cap works at any trial point, even when bisection stops early.

For the converse, evaluate each slope witness at s and at its own
quadratic trial point, clipping the step to the available width.
Take the smaller of the two actual gains, allowing a zero step.
If this is positive, a < 0 < b. Every proposed common contact to
the right of s has value at most F(s) for the minimum-slope witness
by concavity on the original box. The left side uses the maximum-slope
witness. Thus the smaller gain obstructs every common contact,
including those outside [L,R]. A zero lower bound holds trivially.

Lean proves the clipped quadratic comparison, directional upper bound
and two-witness obstruction in clippedGain, commonContactUpper and
commonContactLower. The hull construction, numerical instantiations
and real-variable argument remain external.

## Exact reduction to two offset pairs

For the seven full unpriced boxes, two_peak_contact verifies that the
same pair of offsets minimizes the slope at L and R, and likewise for
the maximum. Write F and G for these two fixed objectives. The two
pairs need not be equal to each other. For every admissible H,

    F' ≤ H' ≤ G'   on [L,R].

Indeed all three priced cubics have the same leading coefficient
k(n-m)h²/D, so each slope difference interpolates linearly between
its endpoint values. This argument even permits ties. The implementation
requires identical selected witnesses at both ends. If the test fails,
common_contact remains available.

For s in the hull, the worst loss is exactly

    max(max F - F(s), max G - G(s)).

For t ≥ s, H(t)-H(s) ≤ G(t)-G(s) by the slope order. For t ≤ s
use F instead. This suffices since each H has its maximum inside the
hull, and both bounding objectives belong to the family. Lean proves
the interpolation and gain comparisons in affineOrder, orderedGain
and twoPeakCap. The gain proof uses the exact trapezoid identity for
an affine difference, so it needs no integration.

The extreme optimizer brackets [L,U] and [V,R] belong to F and G
respectively. For example at the earliest optimizer the minimum
slope is zero in the interior (or has the appropriate boundary sign),
and F attains it. Strict concavity gives the claim. Between these
peaks the first loss increases and the second decreases, so their
crossing minimizes the maximum. Outside the peaks, moving toward
them improves both objectives.

For a peak in [u,v] use its value at u with one-sided error at most

    max(0, H'(u)) (v-u).

Bisect the difference D of the sampled losses. It is monotone even
with these constant peak errors. Since the cubic terms cancel, D is
quadratic. When the final endpoints l,r bracket zero with distinct
values, use the zero s of their secant. If c is the quadratic
coefficient, secantResidual gives

    D(s) = c (s-l)(s-r),     |D(s)| ≤ |c| (r-l)²/4.

Otherwise take the midpoint. In either case add the peak errors to
the respective sampled losses before taking their maximum E. This
upper bound remains valid even if the sampled crossing is unresolved.

## Locating every competitive contact

Write f,g for the two sampled losses at s and p,q for F'(s),G'(s).
For any t with worst loss at most B, the same feasible challengers
and global concavity give

    f + p(s-t) ≤ B,     g + q(s-t) ≤ B.

These inequalities hold on the original box. Only the identification
of the slope witnesses at s needs the hull argument. For p < 0 < q,
multiply by q and −p and add to eliminate t. Alternatively solve
each inequality separately with B = E. This gives both

    minimax loss ≥ (q f - p g)/(q-p),
    s - (E-g)/q ≤ t ≤ s + (E-f)/(-p)    whenever B ≤ E.

Thus even the entire sublevel set at the computed cap is localized.
Without opposing slopes the code retains the original box and zero
lower bound. A singleton optimizer hull gives an exact answer by
strict concavity. Lean proves the tangent and multiplied inequalities
in contactSupport, contactDual and contactWindow. The numerical
hulls, curvature checks and rational substitutions remain external.

With 128 bisections per search, python -B common_contact.py checks
relative loss widths below 4 × 10⁻⁴⁸ and contact interval widths
below 10⁻⁶⁰ on all seven full unpriced boxes. It also checks containment
of the 192-step loss bounds and contact in the corresponding intervals.
For segment 84949 at unit scale and zero price it verifies

    2.5583642108121718804609656 × 10⁻³⁰ < E
      < 2.5583642108121718804609657 × 10⁻³⁰.

This measures the cost of sharing a contact in the offset model.
It does not give a new bound on Bloch's constant itself.

## Removing the fixed-witness condition

For a priced objective H with cubic coefficient d, put Δ = t-s.
Expansion about the midpoint gives the exact identity

    H(t)-H(s) = Δ [H'(s+Δ/2) + d Δ²/4].

Since d is independent of both offsets, the largest gain uses the
minimum slope for negative moves and maximum slope for positive moves,
evaluated only at the midpoint. The chosen pair is feasible for the
whole move even when it would cease to optimize the slope elsewhere.

For midpoint u, each offset contributes a signed square of its
distance to z = h(2u-1). On an offset interval [a,b] the nearest
point changes formula at a and b. The farthest endpoint switches at
(a+b)/2. Pulling these three thresholds per node back via t = 2u-s
gives at most seven pieces per direction. Ties preserve the value.
On each piece the gain divided by Δ extends to a quadratic, since the
selected offset is constant or equal to z. Sample this quadratic at
the ends and center, then multiply by Δ to obtain a cubic in the
normalized coordinate j. This avoids dividing by tiny displacements.

Split each cubic where its second derivative changes sign. Endpoints
suffice on convex pieces and on monotone pieces. Otherwise bracket
the positive-to-negative derivative crossing by [u,v] in j coordinates.
For P(j) = a+bj+cj²+dj³, the identity in Lean's peakDiscriminant gives
3dP'(j) = (c+3dj)² − (c²−3db). On the decreasing branch of P',
c+3dj is nonpositive. Hence for d ≠ 0 the desired root is

    −c/(3d) − sign(d) √D,    D = (c²−3db)/(3d)².

At depth m set N = 2^m and n = isqrt(floor(N²D)). Then n/N and
(n+1)/N bracket √D. Normalizing before rounding makes the bracket
invariant under positive rescaling, even for nearly quadratic pieces.
Clip to the piece and check the derivative signs exactly. For d = 0
the crossing is rational and needs no rounding.

Write p = P'(u) ≥ 0, q = P'(v) ≤ 0 and w = v−u. The sampled maximum
M = max(P(u),P(v)) is feasible. For p > q the tangent intersection
height H bounds the entire concave piece by slope cancellation

    H = (p P(v) − q (P(u)+wp))/(p−q),
    0 ≤ H−M ≤ −pqw/(p−q) ≤ (p−q)w/4.

The last inequality follows from (p+q)² ≥ 0. Since p−q ≤
(2|c|+6|d|)w on the unit interval, the peak error is at most
(2|c|+6|d|)4^(−m)/4. This controls the inner maximization only.
A zero endpoint slope gives the exact peak by tangency. Lean proves
the strict crossing cap in peakCrossing and the gain identities in
midpointGain and pieceGain. Python handles partitioning, witness
selection, curvature classification, radical rounding and gap checks.

### Fourth-order refinement of a strict crossing

For p > 0 > q the derivative secant vanishes at the interior point
s = (pv−qu)/(p−q). Apply Lean's secantResidual to (b,2c,3d).
With w = v−u the residual satisfies

    R = P′(s) = 3d(s−u)(s−v),    |R| ≤ 3|d|w²/4.

Let [L,H] be the entire concave piece before radical rounding. Take
K = −max(c+d(L+2s), c+d(H+2s)). This is strictly positive since
c+d(t+2s) averages c+3dt once and c+3ds twice. The first term
is nonpositive throughout the piece and the interior term is strictly
negative by the strict crossing and affineness of the curvature.
The exact Taylor expansion and Lean's residualCap give

    P(t) − P(s) ≤ R(t−s) − K(t−s)² ≤ R²/(4K)
                ≤ 9d²w⁴/(64K).

Thus the sampler can raise its feasible bound to include P(s) and
intersect the tangent cap with P(s)+R²/(4K). Keeping both caps
preserves the previous guarantee even near a vanishing curvature.
The fourth-order rate holds for K bounded away from zero and applies
only to the inner peak. For P(j)=j−j³ the exact peak squared is 4/27.
At depth m ≥ 2 the lower radical endpoint is at least 1/2, so K=2s
is at least one. The regression checks strict containment by squaring
both rational bounds and tests the width against 9/(64·16^m).

Let A(s), B(s) be the largest gains for left and right moves.
Searching the optimizer hull suffices for s in the hull, as every
objective peaks there. For each objective the full-box left gain is
zero up to its peak and then increases by concavity. The right gain
is nonincreasing by the same argument. Taking maxima preserves both
orders. Thus min(A(s),B(s)) bounds the global minimax loss from below
even for competitors outside the hull. The maximum is attained as the
worst loss at s. Bisect toward the larger side only if the certified
intervals are disjoint. Overlap permits an early return with the
same enclosure guarantee, without assuming a unique crossing.

Run python -B switching_contact.py to check all seven unpriced cases
against the fixed-witness certificates. The script also sets the price
to cancel the mean of the two extreme slopes at the left node's
farthest-endpoint tie. On all seven such boxes the fixed-witness test
fails. The 64-step enclosures have relative widths below 10⁻¹⁷ and
contain the 88-step enclosures. For segment 84949 the resulting
minimax loss is approximately 4.48391775575932 × 10⁻³⁰.

## Intersecting two feasible regret supports

At the final bisection point s retain the actual displacements u < 0
and v > 0 giving positive rational sample gains f and g. For each
move freeze the offsets selected at its midpoint s+u/2 or s+v/2.
The midpoint identity makes the sampled gain exact for that objective.
At a tie either maximizing offset works. Write F and G for these
two priced objectives and M(t) for worst regret at a competitor t.

Concavity gives f ≤ u F′(s) and g ≤ v G′(s), hence p = −F′(s) > 0
and q = G′(s) > 0. Keep the destinations s+u and s+v fixed even
if t crosses one of them. With K = 9k/10, Lean's moveSupport gives

    M(t) ≥ K(t−s)² + max(f+p(t−s), g−q(t−s)).

The lines meet at z = s+(g−f)/(p+q) with common height
E = (qf+pg)/(p+q). By regretIntersection, E is a global lower
bound even if z is infeasible. Moreover any contact with M(t) ≤ U
must lie in [z−(U−E)/q, z+(U−E)/p]. This localization needs no
smoothness of the maximum over offsets.

When z is in the optimizer hull, recompute both directional caps there
and keep the better certified contact. The old lower bound min(f,g)
cannot exceed E. If either sample vanishes, keep the original bounds.
Passing refine=False reproduces the original bisection certificate.

For the seven tie prices above, the exact 64-step tests check a width
reduction by a factor exceeding 10¹⁶, relative width below 10⁻³⁷,
and containment of the refined 88-step interval. These are finite
regressions. A change of active witness between s and z could limit
the gain on other boxes. The Lean lemmas prove the support inequalities
conditional on curvature and the supplied gains. Witness selection and
the numerical enclosures are checked in Python.

## Exact minimum of the two quadratic supports

In displacement coordinates y = t−s, retain the full lower model

    B(y) = K y² + max(f+p y, g−q y).

For K > 0 let x be (g−f)/(p+q) clipped to [−p/(2K), q/(2K)].
Define w = (q−2Kx)/(p+q). Then 0 ≤ w ≤ 1. At a crossing the
two affine terms agree. Below the clipping interval the crossing
lies left of x, so the increasing term wins at x and w = 1.
Above the interval the decreasing term wins and w = 0.
Thus replacing the maximum by the weighted average with weights
w and 1−w preserves the value H = B(x). The average including
the quadratic term has derivative zero at x. Completing its square
gives the global certificate proved by quadraticContact,

    M(t) ≥ B(y) ≥ H + K(y−x)².

This proves exact minimization of the model even when s+x is
infeasible. H dominates E since the affine maximum alone is at
least E. For a feasible upper bound U every minimizer lies within
sqrt((U−H)/K) of s+x. The implementation rounds this radius up
on a rational grid using integer square root and an exact comparison.

At a crossing, crossingRadius gives the additional right and left
distance bounds (U−H)/(p+2Kx) and (U−H)/(q−2Kx), respectively,
whenever the denominator is positive. Intersect these bounds with
the quadratic bracket and the bisection interval. The latter retains
every minimizer by continuity of both directional maxima and the
following strict monotonicity property. A dominant positive directional
regret strictly increases when moving away from its destination
by strict concavity of the fixed witness objective.

contact_interval returns the feasible sample, two loss bounds and
the minimizer bracket. The sample need not belong to that bracket.
The original switching_contact interface omits the bracket.

On all seven tie prices the 64-step contact brackets have width
below 10^-50 and contain the corresponding 88-step brackets. These
checks concern the normalized segment coordinate and the tested prices.

## Eighth-order peak enclosure on a concave cubic piece

Write P(j) = a+bj+cj²+dj³ and A(j) = −c−3dj. On the descending
root bracket [u,v] of P′ suppose P′(u) > 0 > P′(v). The split at
the inflection gives A ≥ 0 throughout. At the secant zero s in
(u,v), A = A(s) is strictly positive since an affine nonnegative
function vanishing there would vanish throughout, contradicting
the slope drop. Set n = s+P′(s)/(2A).

The secant identity P′(s) = 3d(s−u)(s−v) gives

    2A(n−u) = (s−u)(A+A(v)),
    2A(v−n) = (v−s)(A+A(u)).

Thus n stays strictly inside even if one endpoint curvature vanishes
(newtonInterior). The quadratic Taylor formula for P′ now gives
P′(n) = 3d(n−s)² (newtonResidual). Combining the two identities
as in secantNewton and using (s−u)(v−s) ≤ (v−u)²/4 yields

    |P′(n)| ≤ 27 |d|³ (v−u)⁴ / (64 A²).

For any t on the same concave piece, −c−d(t+2n) equals
(A(t)+2A(n))/3. Its minimum K over the piece is positive and is
attained at an endpoint. Completing the square (newtonPeakCap)
therefore gives

    P(t) − P(n) ≤ P′(n)²/(4K)
                ≤ 729 d⁶ (v−u)⁸ / (16384 K A⁴).

The final constant uses the elementary product bound above and is
checked in rational arithmetic by Python. The order assumes curvature
bounded away from zero. The implementation keeps the tangent and
secant caps as well, and handles exact endpoint roots separately.

For P(j) = j−j³ the maximum is 2/(3√3). At depth m ≥ 2 the
rounded bracket has u ≥ 1/2, hence A ≥ 3/2 and K ≥ 1. The regression
checks containment by squaring and width ≤ 729/(16384·256^m)
at depths 2, 8, 24 and 48. This bound applies to the inner peak
calculation. The outer minimax search has its own contact error.

## Repeated Newton refinement and a sixteenth-order peak enclosure

The first step needs the secant geometry. Subsequent steps have a
simpler invariant. Write R = P′ and B = A(n). Since n is interior,
B > 0. The residual formula gives d R(n) ≥ 0. Set m = n+R(n)/(2B).
For either endpoint t the exact quadratic expansion gives

    2B(m−t) = R(t) − 3d(t−n)².

If m ≤ u then R(n) < 0, hence d ≤ 0. At t = u the right side
is strictly positive, a contradiction. If m ≥ v then R(n) > 0,
hence d ≥ 0 and the right side at v is strictly negative.
This proves strict containment (repeatInterior in Cubic.lean).
Since R(m) = 3d(m−n)², the sign invariant is restored. Thus one
can repeat the step even with zero curvature at a bracket endpoint.

The implementation takes two Newton steps in total. Substituting
the first residual into the second (twiceResidual) yields

    4B²(4A²)² R(m) = 3d [3d (3d(s−u)(s−v))²]²,

where A = A(s). Put H = min_t (A(t)+2A(m))/3 over the original
concave piece. As before H > 0. Applying newtonPeakCap at m and
bounding the secant product by (v−u)²/4 gives

    P(t) − P(m) ≤ R(m)²/(4H)
                ≤ 3¹⁴ d¹⁴ (v−u)¹⁶ / (2³⁰ H B⁴ A⁸).

Lean checks the exact residual identity and the bracket argument.
Python checks the final inequality directly with rational arithmetic.
For j−j³, A,B ≥ 3/2 and H ≥ 1 at depth k ≥ 2. The regression
therefore tests width ≤ 3¹⁴ / 2^(30+16k) and strict containment
of the irrational maximum. The order is for fixed nondegenerate
curvature. Rational numerator and denominator sizes grow with each
step, so further iterations would need a separate cost assessment.

## Exact peak decisions before rounding

For P(t) = a+bt+ct²+dt³ with d ≠ 0, put D = c²−3db and
z = −(c+3dt). On the concave piece z ≥ 0. For a proposed ceiling U set

    H = 27d²(U−a) − 2c³ + 9dbc.
    27d²(U−P(t)) = H − (3Dz−z³).

When the descending stationary point is interior, D > 0 and z there
equals √D. The ceiling therefore needs H ≥ 0 and H² ≥ 4D³. These
conditions suffice over the entire concave piece. Indeed, if 3D ≤ z²
the depressed cubic is nonpositive. Otherwise use

    4D³ − (3Dz−z³)² = (D−z²)²(4D−z²) ≥ 0.

The sign check on H is essential before comparing squares. The Lean
proofs depressedCap and discriminantCap establish sufficiency over
the rationals without adjoining √D. In _sample_peak the ceiling is
an attained sample, so a passing test closes the gap immediately.
The convex piece is already covered by its endpoints.

If the test fails, _stationary checks the reduced numerator and
denominator of D/(3d)² for perfect squares before dyadic rounding.
In the square case the descending root is −c/(3d) minus the signed
square root of this ratio, with sign given by d. A singleton bracket
then yields the exact peak even at depth zero.

For P(t) = t(3−4t)² the peaks at 1/4 and 1 tie. Adding εt for
ε > 0 favors 1 since every other point gains less. For ε < 0 the
old interior witness already beats 1. The regression uses both signs
at magnitude 10⁻⁸⁰ to exercise the comparison independently of the
bracket resolution. These decisions concern the inner maximization
only and leave the outer minimax error estimate unchanged.


## An attained witness for a losing endpoint

The signed square test compares heights but does not supply a point
when the ceiling fails. For d ≠ 0 choose e = 1 for d positive and
e = 0 otherwise. Write h = 1−2e, so x runs from 0 to 1 inward.
The identity inwardFactor gives

    P(e+hx) − P(e) = x Q(x),    Q(x) = A + Bx − Cx²,
    A = h P′(e),    B = c+3de,    C = |d| > 0.

This choice makes the quotient concave for either orientation.
If B > 0 take v = min(1,B/(2C)). Otherwise take v = 0.
For all x in the interval, (B−2Cv)(x−v) ≤ 0 by projection.
Subtracting C(x−v)² from this product gives Q(x)−Q(v).
Thus Q(v) ≤ 0 certifies the endpoint (quotientCap). When Q(v) > 0
and v > 0 the probe itself strictly improves on the endpoint.

The exceptional case v = 0, A > 0 needs a positive displacement.
Take x = A/(A−B+C) in (0,1). Then Q(x) = Ax + Cx(1−x) > 0
(inwardWitness). These cases prove that _endpoint_probe returns
a strict improvement exactly when one exists. The Lean lemmas
verify the factorization and inequalities, with projection and
the choice of step supplied by the rational algorithm.

For P(j) = 4+(j−1)(7j−2)²+εj, the quotient is
−ε−(5−7x)². At negative ε the probe j = 2/7 beats the endpoint
by exactly −5ε/7, independently of rounding depth. At nonnegative
ε the endpoint wins. The depth-zero regression checks both signs,
equality and reflection onto [−1,0]. The probe only guarantees an
improvement, so the stationary enclosure still bounds the remaining
gap when the endpoint loses.

## A sixth-order bound near an endpoint tie

Suppose B = 2Cv with 0 < v ≤ 1 and E = Q(v) > 0. Inward gain
at x = v+y is exactly F(y) = (v+y)(E−Cy²). For x in [0,v],
x Q(x) ≤ vE. On y ≥ 0 the derivative E−2Cvy−3Cy² decreases.
Two rational substitutions into its fixed point equation give

    u = E/(2Cv),    t = E/(2Cv+3Cu).

We have 0 < t < u and vertexResidual gives

    u−t = 3ut/(2v),    F′(t) = 3Ct(u−t) > 0.

Thus if t ≥ 1−v, the far endpoint wins exactly. Otherwise F(t)
beats F(0). The Taylor coefficient of (y−t)² in the exact expansion
is −C(v+y+2t) ≤ −Cv for y ≥ 0. Completing the square and including
the discarded side x ≤ v gives the global bound vertexPeakCap

    max F − F(t) ≤ F′(t)²/(4Cv) ≤ 81 C u⁶/(16 v³).

This is sixth order in E for fixed C and v. The estimate deteriorates
as v approaches zero, so the algorithm keeps the smaller of this cap
and the stationary enclosure. The Lean statements assume the two
step equations and the trial gain inequality respectively. The
derivative argument for clipping is supplied here.

For the reflected 2/7 example above, C = 49, v = 5/7 and E = −ε.
At ε = −10⁻⁸⁰ the new witness moves strictly less than E/70 from
2/7 toward zero in the original coordinate. The certified height
gap is below 10⁻⁴⁸⁰ even at depth zero. A separate regression checks
the returned upper bounds for x(E−(x−v)²) against the signed square
test when the maximum is interior and the exact value otherwise.

### A clipped Newton correction at a quotient vertex

Keep the inward coordinate x and put b = 1−v. The derivative
R(y) = E−2Cvy−3Cy² at y = b is E−C(1−v)(3−v). If this is
nonnegative, return the far endpoint immediately. Indeed for any
0 ≤ x ≤ v+b the gain relative to that endpoint is exactly

    (x−v−b) R(b) − C(x+2b)(x−v−b)² ≤ 0.

This is vertexClip. It also resolves equality without a root search.
Otherwise R(t) > 0 > R(b) puts the earlier trial strictly before b.
Set

    δ = R(t)/(2C(v+3t)),    n = t+δ,    p = min(n,b).

Expansion gives R(n) = −3Cδ² (vertexNewtonSlope). Since R decreases
on the positive ray, R(n) ≤ R(p) < 0. Thus even if n is infeasible,
vertexClipDefect bounds R(p)² by 9C²δ⁴.

Take H = max(vE,F(p)). For x ≤ v the vertex covers the gain.
For x ≥ v the Taylor remainder about p has quadratic coefficient
−C(x+2p) ≤ −C(v+2p). Completing the square gives vertexNewtonCap

    max F − H ≤ R(p)²/(4C(v+2p)) ≤ 9Cδ⁴/(4v).

From t < u and u−t = 3ut/(2v) we get δ ≤ 9u³/(4v²).
Consequently the height error is at most 59049 C u¹²/(1024 v⁹),
of order E¹² for fixed positive C,v. The rate follows here by
substitution. Lean proves the polynomial inequalities before division.
The solver retains the earlier trial and takes the smallest valid cap.
For the reflected 2/7 test the depth-zero gap is now below 10⁻⁹⁶⁰.
The signed square regression also checks the clipping threshold and
both offsets ±10⁻⁸⁰ from it in both orientations.

### A rational correction that stays on the descending side

After clipping Newton, write e = E/C and normalize the slope deficit
by C. At the current point p set

    z = −R(p)/C = 2vp+3p²−e > 0,    k = v+3p,
    K = 4k²−3z,    s = 2kz/K,    q = p−s.

This is Halley's method applied to the quadratic slope. No further
clipping is needed. Indeed k²−3z = v²+3e > 0 gives K > 3k², and

    Kp−2kz = 9p³+(2v+9p)e > 0.

Thus 0 < q < p ≤ 1−v (vertexHalleyInside). Expansion and cancellation
using Ks = 2kz give the exact identity vertexHalleyResidual

    K²(−R(q)/C) = K²(z−2ks+3s²) = 9z³.

In particular the new deficit is positive and less than z/9 since
3z < k² < K/3. The same step can therefore be repeated from q,
even if p was the far endpoint. The solver takes one such step to
limit denominator growth. Both points lie past the unique positive
zero of R, so moving back to q strictly improves the height at p.

With H = max(vE,F(q)), vertexHalleyCap gives the global estimate

    max F − H ≤ 81 C z⁶ / (4(v+2q)K⁴)
              ≤ C z⁶ / (4v⁹)
              ≤ 729 C δ¹² / (4v⁹).

The last two bounds use K > 3v² and the clipped Newton estimate
z ≤ 3δ². Substituting δ ≤ 9u³/(4v²) gives order E³⁶ at fixed C,v.
The uniform factor 1/9 for slope contraction does not depend on v,
although the height estimate still loses precision as v tends to zero.
For the reflected 2/7 tie at tilt −10⁻⁸⁰, the depth-zero regression
now requires a rational enclosure narrower than 10⁻²⁸⁸⁰.

### Uniform relative error as the quotient vertex collapses

Suppose 0 < v < 1 and 0 < e = E/C < (1−v)(3−v). Divide the
inward gain by C and write F(x) = x(e−(x−v)²). The following
bound measures the error against the small improvement over F(v),
even when v and e both tend to zero at unrelated rates.

Set D = v²+3e and choose U > 0 with 0 ≤ U²−D ≤ aU², 0 ≤ a < 1.
Rationalizing the stationary offset gives a feasible trial

    t = e/(v+U) ≤ e/(v+√D) = (√D−v)/3 < 1−v.

For r = e−2vt−3t² the identity (v+U)r = (U²−D)t gives
0 ≤ r ≤ ae (vertexRadicalSlope). The key cancellation is that
G = F(v+t)−F(v) satisfies 2G−te = t(r+t²). Hence G > 0 and

    4(v+2t)G ≥ (2v+4t)te ≥ (e−r)e ≥ (1−a)e².

This is the scale estimate in vertexGainScale. Combining it with
vertexNewtonCap at C = 1 gives, for every x ≥ 0,

    F(x)−F(v+t) ≤ r²/(4(v+2t)) ≤ a² G/(1−a).

Lean proves the outer inequality after clearing 1−a in
vertexRelativeCap. The solver uses the middle expression times C
and keeps the best of all feasible samples and the least upper cap.
These choices can only decrease the gap and increase the measured
improvement over the vertex.

The rounding argument is separate from Lean. For b = max(64, depth),
let m be the numerator bit length of D minus its denominator bit
length, and set h = 2^(floor(m/2)−b−2). Since D > 2^(m−1),
√D/h > 2^(b+1). Taking U = h(1+floor(√D/h)) by integer square
root gives (U²−D)/U² ≤ 2h/U < 2^(−b). Thus the gap divided by
the sampled improvement is at most 1/(2^b(2^b−1)), independently
of v. The depth-zero tests use v = 10⁻⁴⁰ and 10⁻¹⁰⁰ with e equal
to v, 7v² and v³ in both orientations. They also check the signed
discriminant inequality for the returned upper height.

### Cubing the radical defect before sampling

Keep the same dyadic U and b as above, but apply one rational Halley
step to the square root before forming the trial. Write

    W = U(U²+3D)/(3U²+D).

Expanding the difference of squares gives the exact identity

    (W²−D)(3U²+D)² = (U²−D)³.

In particular W is positive and still rounds upward. Dividing by
W²(3U²+D)² = U²(U²+3D)² ≥ U⁶ bounds the new relative squared
defect by a³ whenever the old one was at most a. This is
radicalHalley in Cubic.lean. It requires no lower bound on D
beyond nonnegativity and never subtracts nearby roots in the solver.

Now set t = e/(v+W). The residual satisfies 0 ≤ r ≤ a³e.
If t ≥ 1−v, then

    2vt+3t²−(1−v)(3−v) = (t−(1−v))(2v+3(t+1−v)) ≥ 0,

contradicting e < (1−v)(3−v). Thus the trial stays strictly inside
the interval. The theorem vertexHalleyRelative combines this with
the gain estimate to prove for every rational x ≥ 0

    (1−a³)(F(x)−F(v+t)) ≤ a⁶(F(v+t)−F(v)).

The same bound holds for the computed residual cap by substituting
a³ for a in the preceding scale argument. With a = 2^(−b), the
relative gap is at most 1/(2^(3b)(2^(3b)−1)). At depth zero this
uses 192 in place of 64 in both factors without increasing the
integer square root precision. The tradeoff is larger rational
operands after refinement. The dyadic construction remains outside
Lean. The Python regressions check the strengthened gap on the
collapsed examples above as well as the independent height test.

### A clipped Newton correction after radical refinement

Write F(x) = x(e−(x−v)²), k = v+3t, r = e−2vt−3t² and
h = r/(2k). Suppose 0 ≤ r ≤ a e with 0 ≤ a < 1. The identity

    k² + 3r = v² + 3e

gives 3(1−a)r ≤ a k². Hence 6(1−a)h ≤ a k even when k is
arbitrarily small (vertexStepScale). This controls the cost of
dividing by the curvature a second time.

Take p = min(t+h, 1−v). At t+h the derivative is −3h². If clipping
occurs, the derivative at 1−v is e−(1−v)(3−v) < 0. Monotonicity
therefore gives 0 ≤ z = −F′(v+p) ≤ 3h² in either case. Squaring
the step bound after multiplying by h yields

    16(1−a)² z² ≤ a² r².

For H at least both F(v) and F(v+p), vertexRefinedCap proves

    16(1−a)² · 4(v+2p) · (F(x)−H) ≤ a² r²    (x ≥ 0).

Python retains the best feasible sample, including v+t, and adds
z²/(4(v+2p)) in normalized units. Since p ≥ t, this allowance is
at most a²/(16(1−a)²) times the previous one. Combining with the
earlier gain estimate and putting P = 2^(3b) = 1/a gives

    upper − lower ≤ (lower − F(v)) / (16 P (P−1)³).

The same inequality holds after restoring the additive endpoint
height and positive scale on both sides. This last combination is
checked by exact arithmetic in Python. Lean takes the slope and
clipping inequalities as hypotheses. At b = 64 the denominator
is just below 2^772. Tests include a threshold deficit of 10^−300
to exercise clipping after refinement, plus the exact peak at
v = 1/4, e = 5/16, x = 1/2.

## A Halley correction after clipping

Keep the preceding notation and put D = P−1, M = 12D². Recompute
k = v+3p at the clipped point and set K = 4k²−3z. Since p ≥ t,
the step bound still gives 6Dh ≤ k. Thus

    3Mz ≤ 108D²h² ≤ 3k² ≤ K.

Indeed M ≥ 3, so the first two inequalities give 3z ≤ k².
Lean's vertexBudget packages the estimate assuming 3k² ≤ K.

Take s = 2kz/K and q = p−s. The correction stays inside [t,p]
even when the endpoint cuts off almost the entire Newton step.
To see this, put d = p−t. Then z = 2(v+3t)(d−h)+3d² ≤ 3d²,
so 0 ≤ s ≤ 2d²/k ≤ 2d/3 since k ≥ 3d and k > 0.

The new deficit w = z−2ks+3s² satisfies K²w = 9z³. Squaring
3Mz ≤ K and multiplying by z proves M²w ≤ z without dividing
by z, covering exact stationary points too (vertexContraction).
Since q ≥ t, the curvature denominator at q is at least the
original one at t. Combining the slope bounds gives

    w² ≤ z²/M⁴ ≤ r²/(16D²M⁴).

Using the original gain estimate at t now yields

    upper − lower ≤ (lower − F(v)) / (16·12⁴ P (P−1)¹¹).

This comparison uses t as the common reference because moving
back from p decreases the curvature denominator. Python checks
feasibility, the residual identity and the combined gain estimate
exactly. The Lean lemmas prove the budget and slope contraction
separately. vertexCorrectionInside proves feasibility given the
local bound z ≤ 3d².

### Keeping the curvature gained during clipping

Write d = p−t. The step bound actually gives k ≥ 6Dh+3d ≥
(6D+3)d. Together with z ≤ 3d² this yields

    3(4D+2)² z ≤ 4k²,
    3 M z ≤ K,    M = (4D+2)²−1 = (4P−3)(4P−1).

This replaces 12D² above. The argument uses no division by d or z.
Lean proves this sharpening in vertexSharpBudget. Given the Newton
estimate 4Dz ≤ r, vertexCombinedSlope uses the residual identity
and vertexContraction to prove 0 ≤ w and A w ≤ r for A = 4D M².

For the height comparison let G = F(v+t)−F(v). Since P r ≤ e,
multiplying P r ≤ e and (P−1)r ≤ e−r gives

    P(P−1)r² ≤ e(e−r) ≤ 4(v+2t)G.

With H covering F(v) and F(v+q), vertexNewtonCap bounds
4(v+2q)(F(x)−H) by w² for all x ≥ 0. Using q ≥ t and G ≥ 0,
vertexTransfer and vertexCorrectedRelative give

    P(P−1)A² (F(x)−H) ≤ G.

For the computed interval, take H equal to the best feasible height.
The same comparison applies to the explicit allowance w²/(4(v+2q))
by vertexTransfer with equality in its cap hypothesis. Restoring scale,

    16 P (P−1)³ ((4P−3)(4P−1))⁴ (upper−lower) ≤ lower−F(v).

The denominator lies between 2^2323 and 2^2324 at b = 64. Its ratio
to the earlier denominator tends to 256/81. The Lean results are
conditional on the local inequalities, including the Newton slope
estimate and feasibility. Python checks their instantiation with
exact rationals, including the normalized slope at the corrected point.

### Repeating the correction with a renewed budget

Use the same left sample t throughout. At any right sample p let
d = p−t, k = v+3p and z = 2vp+3p²−e. The left slope r gives
z+r = 2kd−3d². In particular k²−3z = (k−3d)²+3r ≥ 0,
so K = 4k²−3z ≥ 3k² > 0. For the step Ks = 2kz,

    K(d−s) = 2kr + 3d(2kd−z) ≥ 0.

Thus q = p−s stays in [t,p] even without a fresh quadratic bound
on z in terms of d. This is vertexRenewInside.

Write w = z−2ks+3s² for the new deficit. The crucial invariant is

    (k−3s)²−3w = k²−3z = v²+3e.

If 3Mz ≤ K and M ≥ 3, then 3(M−3)z ≤ 4(k²−3z).
Since 0 ≤ M²w ≤ z, the same inequality holds at q with
N = 3+(M−3)M² in place of M. Also Az ≤ r implies AM²w ≤ r.
Lean proves both updates in vertexRenew. They remain valid at
zero deficit and can be iterated without dividing by a slope.

The relative branch in switching_contact.py takes two steps from
the clipped Newton point, starting at A = 4D and M = (4D+2)²−1.
Applying vertexCorrectedRelative with the final factor gives

    16 P D³ (M N)⁴ (upper−lower) ≤ lower−F(v).

At b = 64 the multiplier has 6980 binary digits. This estimate
concerns the local cubic cap. Other enclosures in the minimax
calculation can still determine its final precision.

### Finite trajectories and a depth estimate

The Lean predicate vertexReady records the lower bracket t ≤ p, the
signs M ≥ 3 and A ≥ 0, and the three inequalities

    0 ≤ z,    Az ≤ r,    3Mz ≤ K.

Given one such witness and the three update equations, vertexTrajectory
proves readiness and t ≤ p_n ≤ p_0 at any finite depth n. The induction
uses positivity of v and nonnegativity of t and r to justify the step
denominator at each index. No intermediate sign or feasibility tests
are hypotheses. In particular a clipped initial p_0 ≤ 1−v keeps every
sample feasible. The theorem certifies supplied sequences satisfying the
equations. It does not construct the initial Newton witness.

For the normalized F(x) = x(e−(x−v)²), take H at least as large as
F(v) and F(v+p_n). With Pr ≤ e and P ≥ 1, vertexReadyCap gives

    P(P−1) A_n² (F(x)−H) ≤ F(v+t)−F(v)    for every x ≥ 0.

### A stronger depth bound

The Lean theorem vertexDepth uses the same M and A updates as
vertexTrajectory. It needs only M₀ ≥ 3 and A₀ ≥ 0. The key shift is
U = M−2, since

    U_next − U³ = 3(M−3)(M−1) ≥ 0.

Consequently U_n ≥ U₀^(3^n). Multiplying the A updates gives

    A_n ≥ A₀ U₀^(3^n−1).

Indeed the exponent starts at zero and the next step adds 2·3^n.
This improves the earlier base M₀−3 and gives cubic growth even
for 3 < M₀ ≤ 4. The same theorem proves the conserved relation

    (M_n−3) A₀ = (M₀−3) A_n.

Both sides acquire the factor M_i² at step i. This check requires
no division and remains valid at zero initial multiplier. At M₀ = 3
the budget stays fixed and A_n = 9^n A₀ exactly.

For positive A₀ and P > 1, vertex_rounds estimates how many steps
reduce the allowance G/(P(P−1)A²) by a factor of at least 2^bits.

### Exact budget dynamics and depth planning

Writing T = M−1 gives T_next = T³−3T. If xy = 1 and T₀ = x+y,
the mixed terms cancel, so Lean’s vertexTrace gives

    M_n = 1 + x^(3^n) + y^(3^n)
    (x+y−2) A_n = (x^(3^n) + y^(3^n) − 2) A₀.

The theorem uses rational reciprocal pairs. For arbitrary real M₀ > 3,
the same algebra works with x = (T₀ + sqrt(T₀²−4))/2 and y = 1/x.
At x = 1 the second equation degenerates and the direct 9^n formula
above applies. The Python tests use rational pairs to check precision
targets immediately on either side of the attained bit counts.

To avoid extracting roots or expanding powers, use vertexInvariant
with unit initial multiplier. The exact multiplier F starts at 1 and
satisfies

    F_next = F (3 + (M₀−3) F)².

Lean's vertexMapMono proves monotonicity in both nonnegative
arguments. With A₀ = 1, vertexBracket uses vertexInvariant to sandwich
A_n between any two outward-rounded trajectories. This normalization
loses no generality for positive A₀ since its recurrence is linear
in A and the budget evolves independently.

Python's vertex_round_bounds computes the two first crossing times.
It rounds the initial excess and products outward to 64 significant
bits. For addition of 3 the working unit is at least 2^−64. If the
unit exceeds 3, the lower path adds zero units and the upper adds one.
For f·2^e the test uses bit_length(f²)−1+2e ≥ bits. The upper path
crosses first, giving a lower bound on the required depth. The lower
path gives a sufficient depth, returned by vertex_rounds. Agreement
certifies minimality. At M₀ = 4−2^−100 and eight bits the interval
is [1,2] since upward rounding allows M₀⁴ = 256 while the exact value
is smaller. Lean proves the comparison principle. The implementation
of dyadic rounding is checked separately in Python.

At M₀ = 3 the squared multiplier is 81^n. Binary lifting takes
O(log(bits+1)) rounded products. Start with a power of two in the
exponent whose rounded value reaches the target. Descend through its
binary places, accepting a trial exponent only below target. With
upward rounding the accepted exponent is certainly insufficient.
With downward rounding the rejected endpoint is certainly sufficient.
Each decision halves the exponent interval, so the final rejected
endpoint is one above the accepted exponent. At one million bits both
searches give 157733, improving the previous sufficient 166667.

For M₀ = 7/2 the previous floor(log₂(M₀−2)) estimate gave only
six bits per step. The new sufficient depths for 100 and 1,000,000
bits are 4 and 12 respectively, down from 17 and 166,667. These
bounds concern the local allowance only. Other enclosures may dominate
the final result. The production calculation retains two corrections.

For an independent check, the slack S = K−3Mz obeys

    S_next − S = 3(M−3)(z−M²w).

This follows by writing K as 4(v²+3e)+9z. The Python iterator checks
the identity without dividing by z. Its regression case uses v = 1/4,
e = 5/16, where F(1/2) = 1/8 is the maximum. Four updates from each
of three starts exercise zero deficit, clipping and full Newton travel.
For positive deficits the test sets M = K/(3z), giving zero initial
slack and equality in the first contraction.

### Using both sides of the final stationary bracket

Write F(x) = x(e−(x−v)²) and R(y) = F′(v+y) = e−2vy−3y².
Given 0 ≤ t ≤ p with R(t) ≥ 0 ≥ R(p), put z = −R(p) and

    u = p − z/(2v+3(p+t)).

Lean's vertexSecantLeft gives t ≤ u ≤ p and R(u) = 3(p−u)(u−t).
Thus the secant supplies a new left sample even if the initial right
sample came from clipping. No division by the bracket width is needed.

For any s ≥ u, vertexBracketCap bounds F on the entire half-line x ≥ 0
by H + R(s)²/(4(v+u+2s)), provided H dominates F(v+u) and F(v+s).
Indeed, replace (x,v,e) by (x+2u,v+3u,R(u)). The new cubic differs
from F by a constant, and its argument stays nonnegative. This lets
vertexNewtonCap cover points to the left of the bracket as well.

After the two Halley steps, Python samples v+u and uses the smaller
allowance from s = p and s = u. The first improves the old denominator
by 4u. The second exploits the exact identity

    R(u) = z · 3(u−t)/(2v+3(p+t)).

At fixed v > 0 the second allowance is O(z²(p−t)²) as the bracket
closes. For v = 1/4, e = 1/2, t = 1/3−2⁻²⁰ and p = 1/3+2⁻⁸⁰,
the old right allowance divided by the new minimum is about 1.0412×10¹².
This ratio measures the local allowance only. The sampled lower bound
can also change, and other pieces can determine the final enclosure.

### A second secant with fixed right endpoint

Keep p fixed and set D = 2v+3(p+u). The next zero of the secant is

    w = u + R(u)/D = p − z/D.

The first formula is used in Python. The second lets Lean apply
vertexSecantLeft again. Since D > 0 these agree even when p = u.
The theorem vertexDoubleSecant gives u ≤ w ≤ p, R(w) ≥ 0 and

    D R(w) = 3(p−w) R(u).

It also bounds 4D²(v+3w)(F(x)−H) by [3(p−w)R(u)]² for every
x ≥ 0 and H ≥ F(v+w). Thus the left allowance is multiplied by

    [3z/D²]² · (v+3u)/(v+3w).

This identity holds even for zero initial allowance. The multiplier
is strictly below one since D−3(p−w) = 2v+3(u+w) > 0. The right
allowance also decreases when w > u, by replacing u with w in its
denominator. Sampling w alone suffices on the left since R is
nonnegative throughout [u,w]. Python keeps p as the other sample.

For fixed v > 0 the new left allowance is O(z⁴(p−t)²), using
D ≥ 2v and the preceding estimate. On the narrow bracket above,
the exact rational regression checks a reduction by a factor greater
than 10⁴⁷ relative to the **one-secant minimum**. This comparison
concerns only the additive allowance. It gives no corresponding
factor for the width of the full contact interval.

### Halley from the lower witness

After the two secants, write r = R(w), k = v+3w and set

    K = 4k²+3r,    s = 2kr/K,    y = w+s.

Applying vertexHalleyResidual with signs reversed gives

    K² R(y) = 9r³.

Since k > 0 and r ≥ 0, K is positive and s ≥ 0. Thus R(y) ≥ 0.
If y > p, then R(p)−R(y) = (y−p)(2v+3(y+p)) > 0, contradicting
R(p) ≤ 0. This proves feasibility in vertexLeftHalley even if
the upper endpoint was clipped. For r = 0 the step is stationary.

Take H to dominate both samples at v+y and v+p. Apply vertexBracketCap
with endpoints (y,y) and (y,p) to get the additive allowance

    min(81r⁶/(4K⁴(v+3y)), z²/(4(v+y+2p))).

The left term equals the previous left term times
(3r/K)⁴ k/(k+3s), strictly less than one as a multiplier. The right
denominator increases by 4s. Also F(v+y)−F(v+w) equals
s(R(y)+s(k+2s)), so dropping the old sample cannot lower H when
H is the maximum of the samples. For fixed v > 0 the left allowance
is O(z¹²(p−t)⁶) by the two-secant estimate and K ≥ 4v².
On the narrow rational example above, the regression checks a further
factor exceeding 10²⁰⁰ in the local allowance alone.

### Recovering an upper witness from the Halley residual

Let T = R(y) and a = v+3y. Use the same residual to form

    d = T/(2a),    q = min(p,y+d).

The identity R(y+h) = T−2ah−3h² gives R(y+d) = −3d².
Since R decreases on the nonnegative axis and R(p) ≤ 0, we have
y ≤ q ≤ p and 0 ≤ −R(q) ≤ 3d². In particular the new interval
has width at most d, even if the old right endpoint was far away.
For a stationary point b in this interval the overshoot satisfies

    0 ≤ q−b ≤ 3d²/(2v+3(q+b)).

Apply vertexBracketCap to y,q. The Lean theorem vertexPairedCap
proves that the larger of their two sampled heights plus

    9d⁴/(4(v+y+2q))

bounds the height at every nonnegative argument. The code also keeps
the two earlier allowances. Their sample requirements remain valid
because F(v+q)−F(v+p) = (p−q)(−R(q)+(p−q)(v+2q+p)) ≥ 0.

The ratio of this allowance to the Halley left allowance for T > 0 is
9T²/(16a³(v+y+2q)), at most (3T/(4a²))². Thus for fixed v > 0
the new allowance is O(z²⁴(p−t)¹²). Keeping the minimum matters when
T is large compared with a². The narrow bracket regression compares
the allowances directly and checks a further factor above 10³⁰⁰.
This estimate applies only to the local cubic maximization.

### Returning from the upper witness

Write D(s) = −R(s), A(s) = v+y+2s. Starting at the clipped q, take

    h = D(q)/(2(v+3q)),    r = q−h.

Theorem vertexReturnCap proves y ≤ r ≤ q, D(r) = 3h² and a global
height bound using the two samples y,r with allowance

    L = 9h⁴/(4A(r)).

Indeed 2(v+3q)(r−y) = R(y)+3(q−y)². Also
(v+3q)²−3D(q) = v²+3e > 0, so 6h ≤ v+3q.
Consequently 4D(r) ≤ D(q) and A(q) ≤ 2A(r). Together these give

    8L ≤ D(q)²/(4A(q)) ≤ 9d⁴/(4A(q)).

The factor eight is sharp for this comparison with the actual q
deficit as y=e=0 and q/v tends to infinity for general upper witnesses.
For the clipped construction D(q) ≤ 3d² gives h ≤ 3d²/(2v), hence
L = O(z⁴⁸(p−t)²⁴) at fixed positive v. The narrow example checks
a further factor above 10⁶⁰⁰ against the paired allowance.

The old p allowance is redundant. For p ≥ q > 0,
qD(p)−pD(q) = (p−q)(3pq+e) ≥ 0 and qA(p) ≤ pA(q).
Thus D(q)²/A(q) ≤ D(p)²/A(p). At q=0 the left deficit vanishes.
The code still takes the minimum with the left Halley allowance.
Only the local height error is compared here.

## Closing the return bracket by a chord

For the Python refinement let l = y - D(y)/(2v+3(y+r)).
Convexity puts this chord zero between y and the stationary point.
Exactly -D(l) = 3(l-y)(r-l), so the left allowance now uses a product
of the two subinterval lengths. Both allowances weakly decrease since
D increases and the denominators grow. At fixed v>0, if the initial
lower error is E, the two upper Newton steps give r error O(E^4)
even with clipping. Hence l has error O(E^5) and its height allowance
is O(E^10), compared with O(E^8) from the return alone.

## Actual normalized peak to arbitrary precision

actual_peak.py keeps the original full-segment denominator fixed and
bounds each true displacement by the next alternating arctangent term.
Outside [1/4,3/4] expand the squares and use t(1-t)<=3/16 and absolute
offset below h/100. Even the lower midpoint beats this bound. Inside,
both distances are positive, so opposite corners give pointwise upper
and lower cubics. The upper derivative changes from positive to negative
and is quadratic, hence has exactly one interior zero. Each distance is
below 1.01h, so differentiating both weighted squares bounds the absolute
slope by 10 max(m,n) h^2. Bisection and this bound certify the upper
endpoint, and the lower corner at the same sample certifies the lower.
The winning segment starts at 84949 microradians. Its normalized peak
begins 0.2499903232984146628193692482642889233572.

## Analytic strip for the conditional angular projection

Use the definitions from BlochFresh/ConditionalShift59.lean at
3be1735 on research/five-codex. Its radius_projection59 is an axiom.
Here is a proof of a portion of that assertion independent of the
shifted grid and of the other axioms there.

Let f be holomorphic on the unit disk, f'(0)=1, with
(1-|z|^2)|f'(z)|<=1. Set R=.59 and P(u)=Re(f(Ru) conjugate(u)).
Suppose (P(u)+P(-u))/2 >= L=.4485705 for every unit u.
For any three unit directions u_i with nonnegative weights summing
to one and weighted mean zero, let M_j be their weighted jth power
sum. Then

    |M_3| <= 1/40000  implies  average P >= .44856406.

Write e_j for elementary symmetric polynomials in the directions.
Since e_2=e_3 conjugate(e_1), M_2=-e_2 and M_1=0, we get

    sum M_j z^j = (1-e_1 z)/product(1-u_i z).

Taking the odd part gives M_3 z^3 / product(1-u_i^2 z^2), where
M_3=e_3(1-|e_1|^2). Hence |M_(2m+3)| <= binom(m+2,2)|M_3|.

For f=sum a_n z^n, split the weighted projection into the odd-degree
contribution H and the even-degree contribution J. The constant
cancels by balance and H>=L by the antipodal assumption. Parseval
on radius s=.84 bounds the sum of n^2 |a_n|^2 s^(2n-2) over n>=2
by E=(1-s^2)^(-2)-1. Denote its odd and even parts by X and Y.
Cauchy-Schwarz, with q=(R/s)^4, gives

    (H-R)^2 <= X R^6/s^4 (1/9 + q/25 + q^2/(49(1-q))) = X A,
    J^2 <= Y |M_3|^2 R^8/(16s^6) (1+q)/(1-q)^3 = Y |M_3|^2 B.

The first line uses |M_j|<=1. In the second, degree two cancels
and binom(m+2,2)/(2m+4)=(m+1)/4. If H<=.45 then Y<=E-.14^2/A
and |J|<=.255/40000, within the margin. Otherwise use Y<=E.
angular_strip.py verifies both rational comparisons.

For the repository's directions rot times u(t), u(-t), -u(tv)
with u(x)=(1+ix)/(1-ix), put c(x)=(1-x^2)/(1+x^2).
Expanding |e_1|^2 gives |M_3|=4c(t)(c(tv)-c(t)) for
0<=t<=3/5, |v|<=1. In particular 8t^2(1-v^2)<=1/40000
suffices. The remaining triples still require an angular estimate.

## Equilateral neighborhood without the antipodal assumption

Keep the notation of the angular strip. Whenever |e_1|<=.026 the
projection exceeds .44856406 using just Bloch normalization.
This covers the opposite end |M_3|>=.999324 of the canonical triples,
where M_3/e_3 is nonnegative.

Rotate the equilateral comparison triangle to the three cube roots
of e_3. Its weights are equal. For f'(z)=sum d_k z^k define

    H(w) = sum Re(d_(3j) e_3^j) w^j = sum h_j w^j.

Then |H(w)| <= 1/(1-r^2) for |w|<=r^3. Indeed before taking real
coefficients this is the average of f' at the three cube roots of
e_3 w. Symmetrizing with the conjugate polynomial series preserves
the estimate. The desired equilateral value is sum L_j h_j with
L_j=R^(3j+1)/(3j+1).

Each row of equilateral.py gives a radius r, contractions a,u and
price b. Add the nonpositive expression

    b (Re(u H(r^3 a)) - 1/(1-r^2))

to the value. This gives a lower bound with constant term
R-sum b(1/(1-r^2)-Re u). The coefficients at j=1,...,10 nearly
cancel. Use |h_j| <= s^(-3j)/(1-s^2) by Cauchy on each residual.
Every row radius and R must lie strictly below s < 1. For DATA
at terms=24 the signed sum runs through j=37. With the geometric
tail estimates below, choosing s=39/40 instead of 24/25 gives
an equilateral lower bound strictly above .464028 by exact arithmetic.
This choice does not change the separate Parseval certificates.

For general balanced triples compare M_j to the equilateral moments
N_j, equal to e_3^(j/3) on multiples of three and zero otherwise.
The cubic recurrence gives

    M_j-N_j = e_3(M_(j-3)-N_(j-3)) + e_1 M_(j-1) - e_2 M_(j-2).

Since |e_2|=|e_1|, we have |M_j-N_j|<=b_j |e_1| for b_0=b_1=0,
b_2=1 and b_j=b_(j-3)+2. In particular b_j<=2j/3. Cauchy-Schwarz
with the previous Parseval estimate bounds the projection difference
by |e_1| times the square root of

    R^2 E sum (R/.84)^(2j) b_j^2/(j+1)^2.

The script certifies this square root below .551 using a geometric
tail from j=40. Subtraction proves the claim.

## Removing the geometric assumptions from the common-circle branch

Here are paper proofs for the geometric reductions in VariableRadius47
and its canonical representative step at 3be1735. Write P(u) for any
continuous real function on the unit circle. Then

    max_c min_u (P(u)-Re(c conjugate(u)))
      = min balanced average of P on at most three directions.

The left side is at most every such average by cancellation. The
minimum as a function of c is Lipschitz and bounded above by
max P - |c|, so a maximizer exists. At that center the compact set
of minimizing directions must contain zero in its convex hull.
Otherwise the closest point of its compact convex hull to zero
gives a vector w with uniformly positive dot product on the set.
The same holds on a neighborhood. Subtracting a small positive
multiple of w from the center increases the minimum there, and
on the compact complement the original strict gap absorbs the
change. This contradicts maximality. Caratheodory in the plane now
gives at most three minimizing directions balancing to zero, and
their average realizes equality.

Combine duplicates and drop zero weights. Two directions must be
antipodal with equal weights, represented by t=v=0. For three distinct
directions with positive weights all successive arc gaps are below pi.
Choose a smallest gap 2 alpha, so alpha<=pi/3, and rotate its midpoint
to one. Write the directions as exp(+/- i alpha), -exp(i beta).
The other gaps pi-alpha +/- beta imply |beta|<=alpha and
3 alpha+|beta|<=pi. Set t=tan(alpha/2), v=tan(beta/2)/t. Then
t<=1/sqrt(3)<3/5, |v|<=1. Expanding the nonnegative cosine of
(3 alpha+|beta|)/2 gives exactly

    (3-t^2)t^2 |v| <= 1-3t^2.

The real balance equation gives third weight
w=cos(alpha)/(cos(alpha)+cos(beta)). The imaginary equation gives
the first two weights' difference w v(1+t^2)/(1+t^2 v^2).
These are precisely the parameters in jointProjection18. Conversely
the displayed weights are nonnegative throughout the original box:
cos(alpha)>0 and |beta|<=alpha<pi/2 imply
cos(alpha)|sin(beta)|<=sin(alpha)cos(beta). This also justifies
reparametrizing any original triple after dropping zero weights.

canonical_cover.py checks all 49 historical rectangles by subdivision.
On each elementary closed rectangle failing the canonical inequality
at its lower left corner the inequality fails throughout, since
t^2(3-t^2) increases in this range. This excludes 163 rectangles.
Each of the other 539 lies in a single listed closed rectangle.

Finally take P(u)=Re(f(Ru) conjugate(u)) for f holomorphic past the
closed radius-R disk. If the balanced minimum is at least r>0, choose
the maximizing c. For |w-c|<r the loop f(Ru)-w has strictly positive
projection on u, so its segment homotopy to u avoids zero. Winding
number one gives exactly one simple preimage inside by the argument
principle. Local inverses agree by uniqueness, producing a single
holomorphic inverse on the disk centered at c of radius r.
The same argument works for translated source disks. This establishes
the geometry and inverse implication independently of the remaining
analytic projection estimates on the rectangles.

## Enlarging the equilateral neighborhood to 0.044

Keep the same hypotheses, comparison triangle and radius R=.59.
For |e_1|<=r=.044 define c_0=c_1=0, c_2=1 and recursively

    u_j = 1 if 3 divides j, otherwise min(1,r c_j),
    c_j = c_(j-3) + u_(j-1) + u_(j-2)   (j>=3).

Inductively |M_j-N_j|<=c_j |e_1| by the cubic recurrence, since
|M_i|<=1 by convexity and N_i vanishes off multiples of three.
Also c_j<=b_j, so the old geometric tail still works. Applying
Parseval at s=.81 with E=(1-s^2)^(-2)-1 gives a motion constant
below .33 by local_motion in equilateral.py. The projection thus
exceeds .4633-.044*.33=.44878 throughout this larger region.

## Separating the derivative energy extends the radius to 0.070

Use s=.75 and r=.07 in the preceding recursion. Let x be R minus
the equilateral projection, so x<=X=.1267. Write q=(R/s)^2 and
E=(1-s^2)^(-2)-1. Define A, B and C as upper bounds for the sums

    R^2 sum q^j w_j/(j+1)^2

over positive multiples of three with w_j=1, positive nonmultiples
with w_j=c_j^2, and positive multiples with w_j=c_j^2 respectively.
The code uses geometric tails from 40 with coefficient 1/41^2
for A and 4/9 for B,C.

Cauchy-Schwarz forces at least x^2/A of the Parseval energy onto
multiples of three. Thus the general projection is at least

    R - x - r sqrt(B(E-x^2/A)) - r sqrt(CE).

The loss x+r sqrt(B(E-x^2/A)) increases up to X on its feasible
interval because r^2 B X^2 < A^2(E-X^2/A), by differentiation
and continuity at the left endpoint. The two error terms at X
are below .01254 and .00141 by split_motion. This gives a lower
bound .44935 throughout |e_1|<=.07.

At s=19/25 the same argument covers r=.073. The losses are below
.001459 and .013067 by rational comparison of their squares.
Thus the projection exceeds .448774 throughout this larger disk.

## Coupled energy gives radius .075

Let t be the actual energy on positive multiples of three. Since
x <= min(X,sqrt(At)), the total loss from R is at most

    min(X,sqrt(At)) + r sqrt(Ct) + r sqrt(B(E-t)).

Put T=X^2/A. Up to T the sum increases because r^2 B T < A(E-T)
already makes the first and third terms together increasing.
After T it decreases because C(E-T) <= B T. Both inequalities
are checked by split_motion with coupled=True at s=.76, r=.075.
At T the two errors are below .001270 and .013433 respectively,
giving a projection above .448597.

Keeping the dual residuals through j=23 replaces the first omitted
integration denominator 34 by 73 and each geometric numerator q^11
by q^24. With unchanged contractions this gives a lower bound .46398.
Recompute X using that bound. At s=.762 and r=.0775 the coupled
losses are below .001338 and .014057, giving projection >.448585.

### Parseval on the derivative dual

Take s=.97 for the dual alone. For residual coefficients d_j,
1 <= j < 30, the squared loss is bounded by

    ((1-s^2)^(-2)-1) sum d_j^2 s^(-6j).

Indeed the constant derivative coefficient consumes one unit of
Parseval energy and the other coefficients at indices 3j pair
with d_j by Cauchy-Schwarz. Use the old geometric bound from j=30.
Subtracting this tail and .4642 from the constant leaves a positive
margin whose square exceeds the displayed bound. With this new
equilateral estimate, s=.762 for motion and r=.078, the coupled
losses are below .001353 and .014200. Hence the projection exceeds
.448647 throughout this disk.

### Exact third moment on an annulus

Write rho=|e_1|, u=.078 and r=.0835. On u<=rho<=r compare the
positive multiples of three with (1-rho^2)N_j. The error at j=3
vanishes since M_3=e_3(1-rho^2). Starting the recurrence there
subtracts b_3=r from every subsequent multiple's majorant b_j.
Keep the original bounds on nonmultiples, and the original tail
since the new recurrence adds at most two every three indices.

With F=1-u^2, the equilateral loss (1-rho^2)x is at most
F min(X,sqrt(At)), also when x is negative. The same maximization
at T=X^2/A works with r^2 B T < F^2 A(E-T), checked at s=.762.
The two errors are below .001100 and .015228. Consequently the
projection exceeds .4642+u^2(.59-.4642)-.016328 > .44856406.
Together with the inner disk this covers |e_1|<=.0835.

### Sixth moment comparison

Rotate so e_3=1, and put z=e_1, e_2=conj(z), rho=|z|.
Substituting M_1=0, M_2=-conj(z) in the recurrence gives

    M_6 = 1-4rho^2+3rho^4 + (1-rho^2)z^3 - conj(z)^3.

Compare positive multiples with (1-4rho^2)N_j. On u=.0835
through r=.088 the normalized errors (divided by rho) at 3
and 6 are bounded by 3r and 2r^2+3r^3 respectively. Propagate
the latter using unchanged nonmultiple bounds. This only reduces
the old majorants from 6 onwards, so the tail still applies.
Use F=1-4u^2 in the previous maximization at s=.764. The errors
are below .002899 and .016086 and hence the projection exceeds

    .4642 + 4u^2(.59-.4642) - .018985 > .44856406.

Repeating the sixth-moment comparison on .088<=rho<=.09 with
s=.759 bounds the two errors by .003039 and .016435. Hence the
projection exceeds .4642+4(.088)^2(.59-.4642)-.019474, which
still clears .44856406. This joins the preceding disk at .088.

### Exact fourth and fifth moments

With the same rotation M_4=z(1-rho^2)+conj(z)^2 and
M_5=(z^2-2conj(z))(1-rho^2). On u<=rho<=r we may therefore
start b_4 at 1-u^2+r and b_5 at (2+r)(1-u^2), propagating both
improvements through all later indices. On [.09,.091] this gives
losses below .003106 and .016570 at s=.759. The projection is
greater than .4642+4(.09)^2(.59-.4642)-.019676 > .44856406.

### Opposite angular errors

Put h0=1-rho^2, h=1-r^2 and c=cos(3 arg z). At the actual
radius rho, the squared normalized moments at 4 and 5 equal

    (h0+rho)^2-2h0 rho(1-c),   h0^2(2+rho)^2-4h0^2 rho(1+c).

With weights A=R^2 q^4/25 and B=R^2 q^5/36 the subtracted
terms, after multiplying by rho^2, total at least
4u^3 min(Ah,2Bh^2). Keep the old separate majorants for the
positive terms and for propagation to higher moments. On
[.091,.092] at s=.759 this gives errors below .003175 and
.016550, sufficient for the same projection threshold.

At s=.758 the same angular estimate on [.092,.0927] bounds
the two errors by .0032242 and .016668. The lower bound
.4642+4(.092)^2(.59-.4642)-.0198922 exceeds .44856406.

### Grouping angular frequencies through degree 24

On each interval [u,r] use the constant comparison factor
F=1-4u^2 on positive multiples of three. After rotation express
each error M_j-F N_j as a polynomial in z and its conjugate by
the cubic recurrence. Expand the weighted squared error separately
on multiples and nonmultiples. A product of monomials indexed by
(a,b) and (v,w), conjugating the second, has radial exponent
a+b+v+w and angular frequency |a-b-v+w| after taking real parts.
Group all contributions with equal exponents before bounding.

At u keep the constant frequency and add absolute values of the
other frequency coefficients. For a term c rho^p cos(k theta)
the change is at most |c|(r^p-u^p), or zero if k=0 and c<0.
From j=25 use |M_j-F N_j|<=2 and denominator at least 26^2.
These bounds replace the two squared error coefficients in the
coupled maximization. angular_check verifies both monotonicity
conditions and compares the sum of square roots by squaring
twice with positive margins. Using s=.758 on [.0927,.094] and
three intervals of width .0002 extends the disk to .0946.

The grouped polynomial estimate does not require F to match a
particular low moment. The residual already includes the exact
difference from F on each multiple. Use F=1-8u^2 on the intervals
with endpoints .0946,.095,.0952,.0954,.0956. The same rational
checks at s=.758 certify the projection through radius .0956.

On [.0956,.0959], [.0959,.0961] and [.0961,.0962] take the
fixed factor F=19/25. The exact residual includes the full
constant offset 1-F in each positive multiple of three.
The grouped angular checks with s=379/500 extend the projection
certificate to |e_1|<=.0962.

### Interpolating the joint squared error

Sum the two weighted squared error polynomials before bounding
their angular frequencies. At fixed angle the radial polynomial
P has P'' >= -C, where C sums |c|p(p-1)r^(p-2) over terms
of degree p>=2 with nonzero frequency or negative coefficient.
Convexity of P(x)+Cx^2/2 bounds P by the larger endpoint bound
plus C(r-u)^2/8. Group frequencies separately at the endpoints.
There is just one geometric tail since the two index sets are
disjoint. Use a single Cauchy-Schwarz estimate against the full
nonconstant Parseval energy. With F=.71 and s=.752 this proves
the projection bound on [.0962,.0964] by joint_check.

### Repricing the derivative constraints

Hold the ten contractions fixed and minimize the linear price
penalty plus the Euclidean norm of the weighted residual times
the square root of the Parseval budget. Numerical optimization
suggests the integer prices in equilateral.py. The exact check
uses s=.97 and 38 terms, including the geometric tail, to certify
an equilateral projection above .464328 independently of the
optimizer. At s=.752 and F=.71 the joint interpolation then
covers [.0964,.0971] with the same .44856406 threshold.

### Seven constraints with variable sampling points

Varying the sample radii and both contraction angles along with
the prices yields the seven rows REFINED. Radii and contraction
components are in units of 10^-7 and prices in units of 10^-12.
The rational dual check bounds the two contraction norms in each
row and verifies a projection above .46871 with s=.97 and 38
terms. No optimality of the numerical search is required.

With this lower bound the joint polynomial check at s=.75 works
on [.0971,.115] with F=.71 and [.115,.117] with F=.66. On the next
two intervals [.117,.1175] and [.1175,.11752] the same s works with F=.68. Together
with the preceding certificates this covers |e_1|<=.11752.

Keeping the seven rows fixed, moving the Parseval circle to .954
reduces the residual penalty. Taking 52 terms controls the larger
geometric tail and certifies .468735. This extends the joint check
through .1176 with s=.75 and F=.68 on [.11752,.1176].

The same .468735 certificate with s=.75 and F=.68 also passes
on [.1176,.11763], giving coverage through .11763.

Reoptimizing prices on the .95 Parseval circle gives zero weight
to row five. The remaining six constraints with 64 terms give
.468744 and certify [.11763,.11767] with s=.75 and F=.68.

The six-row certificate alone covers the entire interval from zero.
Use the .468744 lower bound in joint_check on [0,.115] with F=.71
and [.115,.11767] with F=.68, both at s=.75. The first interval
uses the polynomial endpoint at zero, where only constant terms
survive. These two tests subsume the earlier subdivisions.

### Convexity on the full radial interval

At fixed angle, a band c r^p cos(k theta) contributes at worst
-|c| p(p-1) Rmax^(p-2) to the radial second derivative for p>=2.
For k=0 only negative coefficients need this allowance. Retain the
positive constant curvature from the frequency-zero quadratic.
At Rmax=.11767, s=.75 and F=.68 this quadratic dominates the
summed adverse bounds by exact rational comparison. The truncated
energy is convex on each ray, so the larger of the two endpoint
bounds suffices. Add the uniform tail afterwards. This replaces the
two subdivisions above with one check using the same six rows.

### Moving the six sampling points

Allowing radii through .82 and reoptimizing both angular contractions
and the prices gives the integer rows shifted in equilateral.py.
At Parseval radius .95 the 64-term rational test certifies .469318.
Using that projection with s=.75 and F=.68 covers [0,.1202] in
one joint check. The optimization only supplies candidate rows.

The six rows expanded allow sampling beyond .82. The largest radius
is .8690672, still below the .95 Parseval circle. Using 82 terms
to control the tail gives the rational lower bound .470393 and
certifies [0,.1248] with s=.75 and F=.68.

### Crossing one eighth

The seven active rows in seven use the .96 Parseval circle and
100 terms. Their rational projection exceeds .470483. With s=.75
and F=.68 the joint test covers [0,.12526], including 1/8.

Retuning the seven rows on the .95 Parseval circle gives adjusted.
With 100 terms the exact projection exceeds .470491. The single
interval check at s=.75 and F=.675 covers [0,.1253].

Two further samples were selected by testing the directional derivative
of the residual norm against new rows and then varying all nine rows.
The largest sampling radius is .92. At Parseval radius .95, 170 terms
suffice to certify .470575. The joint check covers [0,.1257] with
s=.75 and F=.675. Only the rounded integer rows enter the proof.

Three more directional searches followed by joint reoptimization
give twelve active rows. The maximum sample radius remains .92.
At Parseval radius .95 the 170-term rational bound exceeds .470586.
With F=.67 and s=.75 the joint check covers [0,.12576].

Varying the Parseval radius jointly with the twelve rows gives
variable_circle. At .97729 the maximum tail ratio is (.92/.97729)^3,
so 104 terms suffice for the .470613 projection certificate. The
joint test at s=.75 and F=.67 covers [0,.125876].

Using analytic derivatives in the numerical search and allowing
samples up to .94 gives the twelve rows outer. At Parseval radius
.979596, 150 terms certify .470625. The joint check with s=.75
and F=.67 covers [0,.125934] with angular terms through degree 30.

To select the twelve prices, write the truncated objective as
R + cᵀw − sqrt(K) ||b+Aw||, with K=(1−s²)⁻²−1. Here b contains
the scaled integral coefficients for indices 1 through 141, A
contains the corresponding scaled sample columns, and c contains
the constant coefficient changes per unit price. Let p minimize
||b+Ap|| and solve (AᵀA)q=c. Orthogonality of b+Ap to Aq gives
the stationary candidate

    w = p + q ||b+Ap|| / sqrt(K−cᵀq).

Indeed, substitution gives Aᵀ(b+Aw)=c ||b+Aw||/sqrt(K).
The numerical solve only selects candidates. The rational check
uses rounded nonnegative prices and includes the omitted tail.

The fine rows use units of 10^-8 for sample radii, 10^-12 for contractions
and 10^-13 for prices. At Parseval radius .9795885 the certificate with
N=140 exceeds .47062635096282538. The earlier endpoint comparisons
use the weaker target .47062635096250. The exact squared comparison includes
indices 1 through 141 before the geometric tail starts at 142. For the scaled residual sequence
let S be the retained sum of squares. Write the geometric majorants
at offset k as c_i q_i^k. For the integral term use the denominator
3N+7 where N is the first omitted index. At offsets k=0,1
compute signed residuals P and Q by advancing each complex power
and scaling by s^(-3(N+k)). Start all geometric series at k=2.
For a multiplier w with phase and amplitude contractions of squared
norms t and u, put A=f(t) and B=f(u), where

    f(t) = (1+t)/2 - (1-t)^2/8.

For 0 <= t <= 1 the AM-GM error is
(1-t)^2/(2(1+sqrt(t))^2) >= (1-t)^2/8. Thus f(t) still bounds
the norm from above and is at most one. For k >= 2 the row
is bounded by M D^(k-2), with D=q A and M=w B D^(N+2).
The integral row has M=R q^(N+2)/(3N+7) and D=q.

For the absolute tail retain |P| + |Q| and the integral contribution
M/(1-D). For each nonzero multiplier row write the weighted complex
terms starting at offset two as z w^j with envelope H_j=M D^j.
The inequality 2|x| <= H_j + x²/H_j for x=Re(z w^j) saves
(H_j-|x|)²/(2H_j) over the envelope. Using twice the real part
squared equals the squared modulus plus the real part of the square,
the row bound sums to

    M/(2(1-D)) + (|z|²/(1-|w|²/D) + Re(z²/(1-w²/D)))/(4M).

Both series converge since |w| <= D < 1 and D is positive.
Call the two summands L and J. Replacing H_j by c H_j in the
inequality gives cL + J/c for every positive c. Its infimum is
2 sqrt(LJ), including when J=0 by taking c to zero. Equivalently
apply Cauchy-Schwarz with weights H_j. The code rounds sqrt(4LJ)
up on the grid of spacing 2^(-160) using integer square root and
an exact squared comparison, retaining L+J if smaller.

Apply the same estimate separately to the even and odd offsets.
The even parameters are (z,w²,M,D²), the odd ones (zw,w²,MD,D²).
Each subsequence can choose its own scale. Before rounding this is
at least as sharp as using a common scale, since the two objectives
at any common scale sum to the original objective. After rounding
take the smaller of the two certified bounds. Repeat this split
inside each parity class to obtain the four progressions modulo 4.
For residue r the parameters are (z w^r,w^4,M D^r,D^4). Taking
the minimum separately at each split also permits refining just
one parity class if rounding makes the other refinement worse.
For the absolute estimate, combine three rounds of the four residue
classes into the signed residual sum. At indices N+2 through N+13
add the integral and all multiplier contributions before taking
absolute values. This retains cancellation between rows. The geometric
estimate then starts at N+14 with integral denominator 3(N+14)+1.
The Parseval estimate
continues to start its tail at N+2.

For the squared
bound, in each group g of equal radii
put C_g = sum M_i and U_g = max D_i. At offset k >= 2 the group
contributes at most C_g U_g^(k-2) because each D_i <= U_g. Summing
the expanded square gives

    T = P² + Q² + sum_{g,h} C_g C_h/(1-U_g U_h).

Applying Cauchy–Schwarz once to all nonconstant indices bounds
the squared error by ((1−s²)⁻²−1)(S+T). The degree-30 joint check at s=.75
and F=.67 covers [0,.12594].

At either radial endpoint let t be three times the angle. The triangle
inequality on the geometric sum gives |1-exp(int)| <= n|1-exp(it)|.
After squaring, a negative coefficient of cos(nt) can therefore gain
at most n^2 times its absolute value times (1-cos(t)) relative to
angle zero. If the cos(t) coefficient covers their sum, evaluate at
zero exactly. Otherwise retain the absolute band bound. This check
extends the fine certificate to [0,.125942741316] at s=.750469 and
F=.669615 through degree 40. At these fixed parameters the squared
margin test fails at .125942741317. This locates a limit of this
particular estimate without ruling out larger radii by other estimates.
Keeping the same parameters and extending the sum through degree 60
certifies [0,.125942741601]. The test fails at .125942741602.
Degree 80 gives the same two outcomes on this grid.
At degree 60, changing s to .75046858 and F to .66961488 certifies
[0,.125942741602] and fails at .125942741603. These rational choices
come from minimizing the squared error minus the squared margin
numerically at the previous endpoint. The checks use exact arithmetic.
With the stronger Parseval target .47062635096282538 and the same
degree and parameters, the interval reaches .125942741603 and the
test fails at .125942741604.

For each nonzero contraction pair (a,b) in the fine rows, replace each
coordinate x by sign(x) floor(sqrt(10^32 x²/(a²+b²))) in units of
10^-16. Rounding toward zero keeps the sum of squared coordinates
at most one. With prices and sample radii unchanged, the Parseval
radius .97958926 at N=140 gives a lower certificate .47062635096332950.
At degree 60 with s=.75046858 and F=.66961488 the joint test now
passes at .125942741605 and fails at .125942741606.

### Adding samples by directional derivatives

Let H = sqrt(K)(b+Aw)/||b+Aw|| for the truncated problem with
indices 1 through 221. Write X = (r/s)^3 exp(iu), where s is the
Parseval radius. For a new sample with complex amplitude Y of
modulus one, the derivative of the objective in its price at zero is

    Re[Y (1 − Σ H_j X^j)] − 1/(1−r²).

Thus the best phase cancels the argument of the parenthesis. Search
over r and u for a positive derivative, append that column and refit
all prices before searching again. Four iterations with r at most
.969 gave the sixteen rows in expanded. The search is heuristic.
The exact check uses radii in units of 10^-8, contractions in units
of 10^-10 and prices in units of 10^-13. At s=.97958961 the tail
starts at 222 and the certificate exceeds .47062763382250.
The degree 60 joint check with angular radius .75046858 and
F=.66961488 covers [0,.125948].

For the next sixteen columns fix r=.969 and scan 1025 equally spaced
angles in [0,π]. Refine the best angle by scalar minimization of the
negative derivative within .004 radians, choose the amplitude as above,
and recompute H after each price fit. All 32 final prices are positive.
With the same scales, radii for the first sixteen samples, Parseval
radius and truncation, the exact check exceeds .47062985 and extends
the degree 60 joint interval to [0,.125957].

For the rotated certificate, keep the first twelve contractions
and all sample radii fixed. Vary the two phases in each remaining
row by up to .045 radians and the Parseval radius s in [.979,.995].
Refit all prices by the stationary formula after each change. For
Z_ji = Y_i (X_i/s³)^j, with X_i including the cubed sample radius,
the derivatives of the truncated objective in the X and Y angles are

    w_i Σ_j j H_j Im Z_ji,
    w_i (Σ_j H_j Im Z_ji − Im Y_i).

These follow by differentiating at fixed prices since the price
gradient vanishes at the stationary fit. The rounded candidate is
checked independently of stationarity. At s=.98599930 with 221
retained indices the rational bound exceeds .4706309479. The same
degree 60 joint estimate now covers [0,.125962].

Keeping these angles fixed, vary the last twenty sample radii
independently in [.95,.975] and refit the prices. For sample radius
r_i the derivative of the truncated objective at a stationary fit is

    −w_i (2 r_i/(1−r_i²)² + 3 Σ_j j H_j Re Z_ji / r_i).

The first term differentiates the price penalty and the second uses
the power r_i^(3j). The rounded radial grid and Parseval radius
.98622331 certify .4706312832 with 221 retained indices. The joint
check at degree 60 covers [0,.125963].

Starting from this radial grid, jointly vary the outer twenty radii
in [.948,.976], both phases by at most .03 radians from the rotated
fit and the Parseval radius in [.982,.99]. The stationary price fit
and the two derivative formulas above allow all 61 variables to move
in the same numerical search. The first twelve samples remain fixed
while all 32 prices are recomputed. The rounded joint_data rows at
Parseval radius .98626491 give an exact lower certificate .4706313626
with 221 retained indices. At s=.75046858 and F=.66961488 the degree
60 joint check covers [0,.125964].

With the first 32 sample positions fixed, repeat the directional
derivative search twelve times at r=.979. At each step scan 1025
angles on [0,π], refine within .004 radians of the best grid angle,
append the sample and refit all prices. At the same Parseval radius
.98626491 the 44 rounded rows certify .47063192227671939, including the tail
from index 222. The degree 60 joint test at the preceding parameters
then covers [0,.125966789560]. At .125966789561 the same margin test fails.

Holding all 44 samples and prices fixed, minimize the truncated
Parseval error over the radius in [.98,.995]. The numerical minimizer
suggests .98691368. Retaining indices 1 through 281 and bounding
the tail from 282 certifies .470631947 at that rational radius.
With s=.75046858 and F=.66961488 the degree 60 joint estimate then
covers [0,.12596689].

Keeping the same 44 sample points, refit all prices by the stationary
formula at each trial Parseval radius in [.986,.991]. The numerical
search uses only indices 1 through 281. To certify the resulting
candidate, take radius .98856333 and the integer prices in
`refitted_prices` divided by 10^14. With the tail from 282 included,
the rational check gives .470632002. Keeping s and F as above, the
degree 60 and degree 90 estimates both cover [0,.1259671336].
Both tests fail at .1259671337 with these fixed parameters. Thus
extending the truncation to 90 alone gains no further grid step of
size 10^-10. This certificate
requires only feasibility of the rounded prices and no optimality
assumption about the numerical search.

At radius .1259671337, sample the degree 60 squared margin minus
the energy penalty at F=.66961488 and F ± .00001. The vertex of
the interpolating quadratic suggests F=.66958402. With s unchanged,
direct rational evaluation at this new factor covers [0,.1259671340].
The interpolation only selects a candidate, so the check remains
valid even when the active angular bound changes between samples.

Retaining indices 1 through 341 with the same 44 prices and Parseval
radius gives the rational certificate .47063200260 including the
tail from 342. To select joint parameters, fit a quadratic in (s,F)
to the earlier squared margin less the energy penalty at .1259671340.
Use the previous center (.75046858,.66958402), both axial offsets
of size .00001 in each variable and the simultaneous positive offset.
At the rounded stationary point (.75046745,.66958409), the degree 60
test with the longer certificate covers [0,.1259671365].

For m grouped tail rows, the checker evaluates the upper triangle of
the symmetric form c_i c_j/(1−q_i q_j), rounding each entry upward
to a multiple of 2^−192 before doubling off-diagonal terms. This
increases the squared bound by less than m² 2^−192 for m positive
and avoids a common denominator across all geometric series.

For j=41,42,43 (or 61,62,63 at degree 60) separately, set A=1 off multiples of three and
A=1+F otherwise, since the equilateral comparison vanishes off 3Z.
With q=(R/s)^2 the omitted energy for indices j+3k is at most

    A² R² q^j (1/(j+1)² + q³/((j+4)²(1-q³))).

This retains the k=0 denominator and bounds every later denominator
below by (j+4)² before summing the geometric series.

With tail_terms=8 the checker keeps eight denominators in each class. Writing
t=q³, the sharper factor multiplying A² R² q^j is

    sum_{k=0}^7 t^k/(j+1+3k)² + t^8/((j+25)²(1-t)).

For k ≥ 8 the denominator is at least (j+25)². The improvement
over freezing from k=1 is strict for 0 < t < 1 already at k=2.

At degree 40 with s=.750469 and F=.669615, the paired checks in
equilateral.py use the same lower bound and radius .125942741317.
One explicit term per class fails the strict inequality there,
while eight suffice. The default remains one for reproducibility.

With the longer certificate .47063200260, degree 60 and eight tail
terms, fix s=.75046745 and F=.66958409. Exact bisection on the
10^−13 grid gives a successful test for [0,.1259671367213] and a
failed test at .1259671367214. The failed inequality concerns only
these parameters. For fixed parameters the polynomial endpoint
calculations can share the two tables of radial powers through degree
2N, since each recurrence step raises total degree by at most one
and taking squared moduli at most doubles the degree.

### A second Parseval tail estimate

Let N be the first omitted index. After division by s^(3N), let z
be the first omitted complex sample before multiplying by its price,
and w the complex ratio after division by s³. Since |w| < 1,

    sum_{k≥0} Re(z w^k)²
      = (|z|²/(1−|w|²) + Re(z²/(1−w²)))/2.

This follows by expanding twice the square of the real part and
summing both geometric series. Multiply each square by the square
of its price. For the integral term use I²/(1−q²), where
q=(R/s)³ and I=R q^N/(3N+1), by freezing the denominator at N.
Round each resulting norm upward to a multiple of 2^−192 and sum.
The triangle inequality in ℓ² bounds the tail norm by this sum.
Squaring gives an independent upper bound, so the checker takes
the minimum with the grouped geometric estimate. The two bounds
retain different information about phase and decay rate.

For N=342 and the 44 refitted prices at radius .98856333, the
grouped estimate for the squared tail is approximately 2.818·10^−21.
The sum of the individually rounded norms gives approximately
1.343·10^−21 after squaring. The checker uses rational arithmetic
throughout the comparison. At the same truncation the target
.47063200260520 gives coverage through .12596713674 at degree 60
with eight explicit terms per residue class, s=.75046745 and
F=.66958409. The earlier adjacent grid tests use .47063200260.

### Strict grid certificate

For fixed prices, radius and truncation let B be the base and P the
nonnegative squared penalty including the tail. The test for k/G is
k/G < B − √P. Write GB=n/d with d positive and set
m=isqrt(floor((dG)²P)). Since n−dk is integral, the strict test is
equivalent to n−dk ≥ m+1, even when the radical is integral.
Thus the largest admissible numerator is floor((n−m−1)/d).
The checker also tests this point and its successor by squaring.

For the N=342 data above and G=10^15 the result is .470632002605205.
Maximality here is relative to this grid and this penalty estimate.

Refining only the grid to G=10^18 gives numerator 470632002605205721.
The next numerator fails the strict certificate with the same N=342
penalty. Integer division by 1000 recovers the earlier numerator
470632002605205 on the coarser grid.

### Splitting the omitted indices by parity

For a row Re(z w^k), the subsequence at k=2l+j has initial value
z w^j and ratio w², for j=0,1. Apply the real energy formula above
to each subsequence. For the integral row the corresponding squared
bound is I² q^(2j)/(1−q^4). Let S_j be the sum of the upward-rounded
norms of these restricted rows, including their prices.

Minkowski bounds each restricted norm by S_j. The supports are
disjoint, so S_0²+S_1² bounds the full squared norm. Before rounding,
the triangle inequality in two dimensions shows that this is at
most the square of the sum of unrestricted row norms. The checker
retains both bounds because rounding can reverse that comparison.

At N=342 with the same prices and radius, the parity split raises
the certified numerator on the 10^18 grid from 470632002605205721
to 470632002605206816, an increase of 1095 grid steps.

For offsets modulo four, the jth row starts at z w^j and has
ratio w^4. Its integral contribution to the squared bound is at most
I² q^(2j)/(1−q^8). Summing the four squared norm bounds refines
the parity split by separating each parity into two disjoint classes.
The checker keeps the smaller estimate after upward rounding.
At N=342 the certified numerator on the same 10^18 grid increases
by 2027 to 470632002605208843.

For N=342 the checker also splits offsets modulo eight. If B(m,j)
bounds squared energy on offsets congruent to j modulo m, replace
it by the minimum of itself and B(2m,j)+B(2m,j+m), first for m=4
and then for m=2. The two subclasses are disjoint. This permits a
different depth in each class when upward rounding matters. Summing
the resulting parity bounds gives a certified numerator of
470632002605210435 on the 10^18 grid, a gain of 1592 steps.

### Signed first terms in the eight residue classes

At N=342, isolate offset j in each class j modulo eight. Sum the
signed real sample contributions at j together with the exact
integral term R q^(N+j)/(3(N+j)+1), where q=(R/s)^3. Square this
sum before rounding upward on the 2^−384 grid. For the remaining
indices the complex row starts at z w^(8+j) with stride w^8.
The integral row has squared norm at most
I² q^(2(8+j))/(1−q^16), with I=R q^N/(3N+1).
The isolated term and suffix have disjoint supports, so add the
rounded square to the squared sum of the suffix norm bounds.
Keep the smaller of this and the unsplit class bound before
combining classes. The resulting numerator on the 10^18 grid is
470632002605269264, an increase of 58829.

### Four signed terms per class

Keep the four offsets j+8l for 0 ≤ l < 4 in each class. At each
offset sum the signed contributions before squaring. Sum these four
squares and round upward once on the 2^−384 grid. The remaining
row starts at z w^(32+j) with stride w^8, and the squared integral
bound becomes I² q^(2(32+j))/(1−q^16). The isolated coordinates
are orthogonal to the suffix. With the same N=342 and prices,
the resulting certificate is 470632002605354220/10^18, a gain
of 84956 grid steps.

### Eight signed terms and separate suffix denominators

At N=342 retain offsets j+8l for 0 ≤ l < 8 in class j, 0 ≤ j < 8.
Round the sum of eight squares upward once per class as above.
The remaining integral coefficients start at M=N+64+j. Since
3(M+8k)+1 ≥ 3M+1 for k ≥ 0, summing the geometric series of squares
gives the class bound (R q^M/(3M+1))²/(1−q^16), where q=(R/s)³.
Thus even the denominator used for the suffix varies with j.

With unchanged prices and radius, equilateral.py returns
470632002605378321/10^18, gaining 24101 grid steps. For joint_check
with u=0, s=75046745/10^8, factor=66958409/10^8, order=60 and
tail_terms=8, the following adjacent r numerators at scale 10^15
give a passing and failing test respectively.

| Lower numerator at scale 10^18 | Pass | Fail |
| --- | --- | --- |
| 470632002605354220 | 125967136744493 | 125967136744494 |
| 470632002605378321 | 125967136744597 | 125967136744598 |

Failure only describes this sufficient test at the fixed parameters.

### Order comparison at fixed tail length

Keep the preceding lower numerator 470632002605378321 and the
same u, s and factor. With tail_terms=12, order 60 still passes
125967136744597 and fails 125967136744598 at scale 10^15.
Order 90 passes 125967136744606 and fails 125967136744607.
Thus increasing the order alone at this tail length certifies
nine additional grid steps between the displayed passing endpoints.
These are local comparisons without a monotonicity assumption.

### Margin after refitting both parameters

Fix r=125967136744606/10^15, order 90 and tail_terms=12, with
the same lower bound L and u=0. Write E for the joint angular
energy and F for the factor. For the squared margin

    M = (R - F(R-L) - 22428203/50000000)^2 - ((1-s^2)^(-2)-1) E

exact rational evaluation gives the following floors.

| s | F | floor(10^24 M) |
| --- | --- | --- |
| 75046745/10^8 | 66958409/10^8 | 12756999 |
| 750467453899/10^12 | 669584086243/10^12 | 14391723 |

For the second row fit a parabola through the central and two
neighboring margins at distance 10^(-6), first in F and then in s,
rounding each vertex to the nearest 10^(-12). The fit uses order
60 with eight tail terms only to select parameters. The order 90
margin increases by more than 12 percent, though the next endpoint
125967136744607/10^15 still fails with these parameters.

### Refined endpoint with the refitted parameters

With u=0, L=470632002605378321/10^18, s=750467453899/10^12
and F=669584086243/10^12, evaluate joint_check at order 90
with 12 tail terms. At scale 10^16 the numerator 1259671367446067
passes and 1259671367446068 and 1259671367446069 fail. The
passing test extends the interval from zero by 7/10^16 over the
previous displayed passing endpoint. The two failures concern
only these fixed parameters and this sufficient inequality.

### Moving the omitted index to 390

Use dual(388) with the same 44 refitted rows, Parseval radius
98856333/10^8, scales (10^8, 10^10, 10^14), certificate grid
10^18 and target 470632002605378321/10^18. The resulting grid
numerator is 470632002605382372, an increase of 4051. This keeps
the eight signed terms per residue class and starts each remaining
suffix at 454+j.

With this new L and the preceding u, s, F, order and tail length,
joint_check passes at 125967136744624/10^15 and fails at
125967136744625/10^15. The passing endpoint extends the previous
one by 173/10^16. The failure concerns this fixed certificate only.

### Finer grid at omitted index 390

For L=470632002605382372/10^18 the following exact checks refine
the passing endpoint by 23/10^17. The two tests are independent of
any monotonicity assumption about the computed energy bound.

```python
from BlochsConstant.equilateral import Q, joint_check

def passes(n):
    return joint_check(Q(0), Q(n, 10**17), Q(750467453899, 10**12),
                       Q(669584086243, 10**12), Q(470632002605382372, 10**18),
                       order=90, tail_terms=12)

assert passes(12596713674462423)
assert not passes(12596713674462424)
```

### Sensitivity to truncation and interval splitting

Keep the preceding L, s and F. At scale 10^17 the adjacent endpoint
tests agree under both of the following changes to joint_check.

| Lower endpoint | Order | Tail terms | Pass | Fail |
| --- | --- | --- | --- | --- |
| 0 | 108 | 16 | 12596713674462423 | 12596713674462424 |
| 12596/100000 | 90 | 12 | 12596713674462423 | 12596713674462424 |

For the split calculation the initial interval from zero through
12596/100000 passes separately at order 60 with 12 tail terms.
Thus a lower order suffices on the initial interval. Neither of
these two changes certifies the next grid point. This comparison
does not rule out other splits or a change in the dual prices.

### Moving the omitted index to 438

Keep the 44 refitted rows and evaluate dual(436) with Parseval
radius 98856333/10^8, scales (10^8, 10^10, 10^14), target
470632002605382372/10^18 and certificate grid 10^20. The signed
prefix now ends at index 501. The returned lower bound is
47063200260538262147/10^20, exceeding the previous certificate
by 24947/10^20.

Use this L in joint_check with u=0, s=750467453899/10^12,
F=669584086243/10^12, order 90 and 12 tail terms. At scale 10^16
the numerators 1259671367446252 and 1259671367446253 pass while
1259671367446254 fails. The larger passing endpoint increases the
previous interval by 107/10^17. Failure refers only to the fixed
test above.

### Adjacent endpoints at scale 10^18

Keeping the omitted index 438 and all parameters above, the exact
test extends the interval from zero by 16/10^18. The following
evaluations check both sides of this local transition directly.

```python
from BlochsConstant.equilateral import Q, joint_check

def check438(n):
    return joint_check(Q(0), Q(n, 10**18), Q(750467453899, 10**12),
                       Q(669584086243, 10**12), Q(47063200260538262147, 10**20),
                       order=90, tail_terms=12)

assert check438(125967136744625316)
assert not check438(125967136744625317)
```

### Moving the omitted index to 486

With the same 44 refitted rows, dual(484) at Parseval radius
98856333/10^8, scales (10^8, 10^10, 10^14), target
47063200260538262147/10^20 and grid 10^22 returns
L=4706320026053826362548/10^22. The gain is 147548/10^22.
The eight signed terms in class j now end at 542+j.

Keeping u=0, s=750467453899/10^12, F=669584086243/10^12,
order 90 and 12 tail terms, joint_check passes for endpoint
125967136744625379/10^18 and fails for 125967136744625380/10^18.
The passing interval extends by 63/10^18. The failure concerns
only this choice of parameters and bound.

### Refinement at fixed omitted index 486

At grid scale 10^20 the two adjacent checks below improve the
passing endpoint by 90/10^20. The second check concerns only
the stated parameters and does not bound other certificates.

```python
from BlochsConstant.equilateral import Q, joint_check

def check486(n):
    return joint_check(Q(0), Q(n, 10**20), Q(750467453899, 10**12),
                       Q(669584086243, 10**12), Q(4706320026053826362548, 10**22),
                       order=90, tail_terms=12)

assert check486(12596713674462537990)
assert not check486(12596713674462537991)
```

### Higher-order check at omitted index 486

Keep the inputs of check486 except for order=96 and tail_terms=16.
Direct rational evaluation still passes at numerator
12596713674462537990 and fails at 12596713674462537991 and
12596713674462538000, all on the 10^20 grid. Thus this increase
in both truncation parameters does not recover the next grid step
at the fixed radius, factor and dual bound.

### Joint quadratic refit at omitted index 486

At r=12596713674462537990/10^20 keep L=4706320026053826362548/10^22.
Use the squared margin M defined above with order 60 and 12 tail
terms. Starting at (s,F)=(750467453899,669584086243)/10^12,
sample M at offsets (0,0), (±1,0), (0,±1), (1,1) in units of
10^(-7). Fit a quadratic in both coordinates, including their
product. The diagonal second differences are negative and the
Hessian determinant is positive. Rounding the stationary point to
the nearest 10^(-15) yields (750467453900486,669584086001629)/10^15.

With this pair, u=0, order 90 and 12 tail terms, joint_check passes
at 12596713674462537993/10^20 and fails at 12596713674462537994/10^20.
This recovers three grid steps. The exact endpoint checks use the
rounded parameters directly and require no interpolation assumption.

### Finer grid after the joint refit

Keeping the 486 retained indices and the jointly fitted pair,
the order-90 test with 12 tail terms extends the passing interval
by 6/10^21. The adjacent failure applies to the fixed parameters.

```python
from BlochsConstant.equilateral import Q, joint_check

def refitted486(n):
    return joint_check(Q(0), Q(n, 10**21), Q(750467453900486, 10**15),
                       Q(669584086001629, 10**15), Q(4706320026053826362548, 10**22),
                       order=90, tail_terms=12)

assert refitted486(125967136744625379936)
assert not refitted486(125967136744625379937)
```

### Endpoint refinement at scale 10^23

With the same 486 retained indices and refitted parameters, the
passing interval grows by 4/10^23. The two exact tests below use
the fixed lower bound without rounding it to the endpoint grid.

```python
from BlochsConstant.equilateral import Q, joint_check

def refined486(n):
    return joint_check(Q(0), Q(n, 10**23), Q(750467453900486, 10**15),
                       Q(669584086001629, 10**15), Q(4706320026053826362548, 10**22),
                       order=90, tail_terms=12)

assert refined486(12596713674462537993604)
assert not refined486(12596713674462537993605)
```

### Higher order after the joint refit

Keep the refitted pair and dual bound of refined486, but increase
the order from 90 to 102 and the number of tail terms from 12 to 16.
At scale 10^23 the numerators 12596713674462537993604,
12596713674462537993605 and 12596713674462537993700 all pass.
The last extends the previous passing interval by 96/10^23.
The larger endpoints 12596713674462537994/10^20 and
12596713674462537995/10^20 both fail for this fixed test.
These checks leave the intervening grid points undecided.

### Adjacent endpoints for the order-102 test

At the same refitted pair and dual bound, direct evaluation extends
the previous passing interval by 192/10^23. The adjacent failure
is specific to this sufficient condition.

```python
from BlochsConstant.equilateral import Q, joint_check

def order102(n):
    return joint_check(Q(0), Q(n, 10**23), Q(750467453900486, 10**15),
                       Q(669584086001629, 10**15), Q(4706320026053826362548, 10**22),
                       order=102, tail_terms=16)

assert order102(12596713674462537993892)
assert not order102(12596713674462537993893)
```

### Higher-order check on the adjacent pair

Keep the dual bound and both refitted parameters in order102.
At order 108 with 20 tail terms the numerator 12596713674462537993892
still passes and 12596713674462537993893 still fails at scale 10^23.
Thus increasing the order by six and retaining four additional
tail terms alone does not certify the next grid point.

### Direct coefficient formula for the rotated moments

Write $x=z$, $y=\bar z$ and let $M_j$ be the moment before subtracting
the fitted factor in angular_energy. The three initial values $1,0,-y$
and the recurrence give
$$
\sum_{j\ge0} M_j t^j
=\frac{1-xt}{1-xt+yt^2-t^3}
=1+\sum_{m\ge1}\frac{(t^3-yt^2)^m}{(1-xt)^m}.
$$
For $j>0$ the coefficient of $x^a y^b$ vanishes unless
$c=(j-a-2b)/3$ is a nonnegative integer and $b+c>0$.
In that case the unique summand has $m=b+c$, and the coefficient is
$$
(-1)^b\binom{b+c}{b}\binom{a+b+c-1}{a}.
$$
This gives random access to each row, including the unit constant
when $3\mid j$. It also proves $a-b\equiv j\pmod 3$, so every
frequency of the squared modulus is divisible by three even after
the constant adjustment at multiples of three.

Direct dictionary equality with the recurrence holds through order
108 (38,386 nonzero entries including the initial unit). The direct
row used for each positive index was

```python
from math import comb

def moment_row(j):
    assert j > 0
    row = {}
    for c in range(j//3 + 1):
        for b in range((j-3*c)//2 + 1):
            a = j-3*c-2*b
            if b+c:
                row[a, b] = (-1)**b * comb(b+c, b) * comb(a+b+c-1, a)
    return row
```

At the first failing order-102 endpoint above, changing only the
factor numerator by any of the four perturbations -10, -1, 1, 10
at denominator 10^15 still gives False in joint_check. These tests
leave other factor choices and joint changes of both parameters open.

### Choosing the angular origin at each radial endpoint

At a fixed endpoint write the truncated energy as
$F(t)=\sum_{n\ge0} b_n\cos(nt)$ with $t=3\theta$. If $b_1<0$,
translate $t$ by $\pi$, replacing $b_n$ by $a_n=(-1)^n b_n$.
Otherwise set $a_n=b_n$. The maximum is unchanged and $a_1\ge0$.
For the translated polynomial $G$,
$$
G(0)-G(t)\ge
\left(a_1-\sum_{n\ge2,\ a_n<0} n^2|a_n|\right)(1-\cos t).
$$
Indeed the geometric sum for $1-e^{int}$ gives
$|1-e^{int}|\le n|1-e^{it}|$. Squaring proves the required
inequality term by term. A nonnegative parenthesis certifies the
maximum at the chosen origin. Radial interpolation uses upper bounds
at both endpoints for each fixed angle, so the two endpoints may
choose different origins.

For angular_energy with inner radius $1/8$, outer radius $1/4$,
$q=2/3$, factor zero, order six and four tail terms, this choice
reduces one split bound by exactly $3481/371589120000$ relative to
testing only the unshifted origin. The joint tests on the same
parameters were unchanged.

Even when the parenthesis is negative, a partial improvement follows.
For $0\le c_n\le |a_n|$ on the negative bands with
$\sum n^2 c_n\le a_1$, retain $-c_n$ in the translated polynomial
and bound the remaining negative coefficients by absolute value.
The resulting upper bound is $a_0+\sum_{n\ge1}|a_n|-2\sum c_n$.
To maximize this saving, fill the smallest indices first. Moving
a unit of budget from a larger index $j$ to a smaller unsaturated
index $i$ increases the saving by $2(i^{-2}-j^{-2})$.

### Moving the omitted index to 534

Keep the 44 refitted rows, the Parseval radius $98856333/10^8$,
the scales $(10^8,10^{10},10^{14})$ and the eight signed terms per
residue class. With `dual(532)` and certificate grid $10^{26}$,
the same eight-term suffix split gives the exact lower bound

    L = 47063200260538263713538739/10^26,

which exceeds the index-486 bound $4706320026053826362548/10^{22}$
by about $8.806\times10^{-19}$. Keeping the fitted parameters
$s=750467453900486/10^{15}$ and $F=669584086001629/10^{15}$,
`joint_check` at order 102 with 16 tail terms passes the endpoint
$12596713674462538370000/10^{23}$ and fails the next endpoint
$12596713674462538380000/10^{23}$. Thus the certified equilateral
neighborhood radius increases from the index-486 value
$0.125967136744625379\ldots$ to a radius strictly above
$0.1259671367446253837$. The two adjacent checks at the stated
fixed parameters are exact rational inequalities. This bound
depends on the longer dual truncation; the failure of the next
grid point does not exclude larger radii with other dual
certificates.

### Finer endpoint at omitted index 532

Keeping the index-532 lower bound, fitted parameters and order-102
settings, two more exact rational tests locate the transition on the
10^20 grid between the previous endpoints. The numerators
12596713674462538373 and 12596713674462538374 at denominator 10^20
pass and fail respectively. Thus the certified radius exceeds
0.12596713674462538373 at these fixed parameters, an improvement of
3/10^20 over the previous displayed passing endpoint. The failure
is specific to this sufficient test and does not bound other dual
certificates or other parameter choices.

One further 10^21 grid test gives the adjacent passing and failing
numerators 125967136744625383739 and 125967136744625383740. Hence
the certified radius exceeds 0.125967136744625383739 at the same
parameters, extending the displayed passing endpoint by another
9/10^21.

Further exact tests on the 10^22 and 10^23 grids give the adjacent
passing and failing numerators 1259671367446253837397 and
1259671367446253837398 at denominator 10^22, and
12596713674462538373976 and 12596713674462538373977 at
denominator 10^23. Thus the displayed passing endpoint rises to
0.12596713674462538373976 at these fixed parameters. The next grid
point fails this specific sufficient test only.

Increasing the angular order from 102 to 108, while keeping the same
index-532 bound, fitted parameters, and 16 tail terms, crosses that
next grid point. On the 10^23 grid the adjacent endpoints are now
12596713674462538373977 (passes) and 12596713674462538373978 (fails).
Thus the displayed passing endpoint rises to
0.12596713674462538373977. The failure at the next endpoint again
applies only to this sufficient test and these fixed parameters.

Resolving the transition on the 10^24 grid with the same order-108
test gives adjacent endpoints 125967136744625383739773 (passes) and
125967136744625383739774 (fails). Hence the displayed passing endpoint
rises to 0.125967136744625383739773 at these fixed parameters.

Raising the angular order to 114 crosses the next 10^24 grid point:
125967136744625383739774 passes and 125967136744625383739775 fails.
Thus the displayed passing endpoint rises to
0.125967136744625383739774 at the same parameters.

### Deeper dual truncation to index 544

Keeping the same 44 refitted prices, Parseval radius, scales, and
certificate grid, extend the dual truncation from 532 to 544 terms
(so the first omitted index is 546). The returned exact lower bound is

    L544 = 47063200260538263716452225/10^26,

which exceeds the index-532 bound by about 2.9135*10^-20. With the
same fitted parameters and order 108, joint_check at the 10^24 grid
passes endpoint 125967136744625383865500 and fails endpoint
125967136744625383865550. Thus the certified radius rises above
0.1259671367446253838655 at these fixed parameters, an increase of
more than 1.25*10^-19 over the previous displayed endpoint. The
failure at the upper endpoint applies only to this sufficient test.

Extending the same dual truncation to 552 terms raises the exact lower
bound to

    L552 = 47063200260538263717363565/10^26.

With the same fitted parameters and order 108, joint_check at the 10^24
grid passes endpoint 125967136744625383904500 and fails endpoint
125967136744625383905500. Thus the certified radius rises above
0.1259671367446253839045 at these fixed parameters. The upper failure
is again specific to this sufficient test.

With 556 dual terms the exact lower bound increases to

    L556 = 47063200260538263717808245/10^26.

At order 108 on the 10^24 grid, endpoint 125967136744625383923500
passes and endpoint 125967136744625383925500 fails. Thus the certified
radius rises above 0.1259671367446253839235 at the same parameters.

Finally, 560 dual terms give

    L560 = 47063200260538263718047458/10^26.

At order 108 on the 10^24 grid, endpoint 125967136744625383934000
passes and endpoint 125967136744625383934500 fails. Thus the certified
radius rises above 0.125967136744625383934 at these fixed parameters.
The lower and upper endpoints are exact rational checks for this
truncated certificate only.

Keeping the 560-term lower bound and the same fitted parameters,
raising the angular order from 108 to 114 makes endpoint
125967136744625383934350 pass on the 10^24 grid, while
125967136744625383934400 fails. Thus the displayed passing endpoint
increases to 0.12596713674462538393435 at these fixed parameters.
The upper failure remains specific to this truncated certificate.

Refining that transition on the 10^25 grid with the same order-114
test gives adjacent endpoints 1259671367446253839343822 (passes)
and 1259671367446253839343823 (fails). Thus the displayed passing
endpoint rises to 0.1259671367446253839343822 at these fixed
parameters. The failure at the next grid point again applies only to
this sufficient test and localized certificate.

One more exact refinement on the 10^26 grid gives adjacent endpoints
12596713674462538393438220 (passes) and 12596713674462538393438221
(fails). Thus the displayed passing endpoint rises to
0.12596713674462538393438220 at the same order-114 parameters and
560-term lower bound.

Refining again on the 10^27 grid gives adjacent endpoints
125967136744625383934382206 (passes) and 125967136744625383934382207
(fails). The displayed passing endpoint therefore rises to
0.125967136744625383934382206 at the same fixed parameters.

A refinement on the 10^28 grid gives adjacent endpoints
1259671367446253839343822065 (passes) and 1259671367446253839343822066
(fails). Thus the displayed passing endpoint rises to
0.1259671367446253839343822065 at the same order-114 parameters and
560-term lower bound.

Refining on the 10^29 grid gives adjacent endpoints
12596713674462538393438220655 (passes) and 12596713674462538393438220656
(fails). The displayed passing endpoint therefore rises to
0.12596713674462538393438220655 at the same fixed parameters.

Adding one more dual term raises the exact lower bound to

    L561 = 47063200260538263718079333/10^26.

At order 114 on the 10^23 grid this gives adjacent endpoints
12596713674462538393575 (passes) and 12596713674462538393576 (fails).
Thus the displayed passing endpoint rises to
0.12596713674462538393575 at these fixed parameters, an increase of
about 1.40*10^-21 over the previous 560-term endpoint. The failure
at the next grid point remains specific to this sufficient test.

Refining on the 10^25 grid with the same 561-term bound gives adjacent
endpoints 1259671367446253839357580 (passes) and
1259671367446253839357581 (fails). The displayed passing endpoint
rises to 0.125967136744625383935758 at the same parameters.

Refining on the 10^26 grid gives adjacent endpoints
12596713674462538393575801 (passes) and 12596713674462538393575802
(fails). The displayed passing endpoint therefore rises to
0.12596713674462538393575801 at the same fixed parameters.

Two more dual terms raise the exact lower bound to

    L562 = 47063200260538263718132052/10^26.

At order 114 on the 10^23 grid this gives adjacent endpoints
12596713674462538393803 (passes) and 12596713674462538393804 (fails).
Thus the displayed passing endpoint rises to
0.12596713674462538393803 at these fixed parameters, an increase of
about 2.30*10^-21 over the 561-term endpoint. The failure at the next
grid point remains specific to this sufficient test.

Refining the 562-term endpoint on the 10^25 grid gives adjacent
endpoints 1259671367446253839380335 (passes) and
1259671367446253839380336 (fails). The displayed passing endpoint
rises to 0.1259671367446253839380335 at the same fixed parameters.

Adding one more dual term raises the exact lower bound to

    L563 = 47063200260538263718181510/10^26.

At order 114 on the 10^23 grid this gives adjacent endpoints
12596713674462538394016 (passes) and 12596713674462538394017 (fails).
Thus the displayed passing endpoint rises to
0.12596713674462538394016 at these fixed parameters.

Adding one more dual term raises the exact lower bound to

    L564 = 47063200260538263718254657/10^26.

At order 114 on the 10^23 grid this gives adjacent endpoints
12596713674462538394332 (passes) and 12596713674462538394333 (fails).
Thus the displayed passing endpoint rises to
0.12596713674462538394332 at these fixed parameters.

Adding one more dual term raises the exact lower bound to

    L565 = 47063200260538263718343086/10^26.

At order 114 on the 10^23 grid this gives adjacent endpoints
12596713674462538394714 (passes) and 12596713674462538394715 (fails).
Thus the displayed passing endpoint rises to
0.12596713674462538394714 at these fixed parameters.

Adding one more dual term raises the exact lower bound to

    L566 = 47063200260538263718400095/10^26.

At order 114 on the 10^23 grid this gives adjacent endpoints
12596713674462538394960 (passes) and 12596713674462538394961 (fails).
Thus the displayed passing endpoint rises to
0.12596713674462538394960 at these fixed parameters.

Adding one more dual term raises the exact lower bound to

    L567 = 47063200260538263718439645/10^26.

At order 114 on the 10^23 grid this gives adjacent endpoints
12596713674462538395131 (passes) and 12596713674462538395132 (fails).
Thus the displayed passing endpoint rises to
0.12596713674462538395131 at these fixed parameters.

Adding one more dual term raises the exact lower bound to

    L568 = 47063200260538263718472896/10^26.

This sets up the next endpoint search at the same order and grid.
