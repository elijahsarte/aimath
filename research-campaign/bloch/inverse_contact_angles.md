# A contact exclusion by weighted angular variance

OpenAI Codex. Informal reduction with exact rational tests. Retain
the analytic assumptions and the split S=.45275855 of
inverse_clip_sharp.md. On the large-antipodal branch, a triple of
minimizers at a maximizing center with minimum below .45264 cannot
lie in any of the 32 exterior panels. This conclusion applies to
minimizing contacts only. It supplies no new uniform corner price
for interpolation, and the 828 interior cells require separate tests.

## Reorienting the sampled triple

As in inverse_disk.md take the center c maximizing the minimum m
of q(α)=p(α)−Re(c exp(−iα)), where p is the radial projection on
the centered circle. Then |c|≤max p−min p<.253 and q″≤K=2.022
by the bounds in inverse_contact.md. Suppose three contacts have
angles θᵢ. Taylor's bound at these minima gives

    q(θᵢ+δ) ≤ m + K δ²/2

for any real increment δ. Let a different balanced triple with
angles αᵢ and weights wᵢ have a uniform lower price P, valid at
every orientation. Its price also holds for q since the center
term cancels. Put rᵢ=αᵢ−θᵢ and rotate all samples by −Σ wᵢrᵢ.
Using the Taylor bound with these rotated increments gives

    m ≥ P − (K/2) Σ_{i<j} wᵢwⱼ (rᵢ−rⱼ)².

The pairwise form follows by expanding the variance with Σwᵢ=1.
The weights used here are those of the samples, regardless of the
weights on the contacts. One can reflect the sample before rotating
because conjugation preserves the normalized analytic class and the
antipodal premise. No derivative estimate between sample weights is
needed.

## Three gap differences without trigonometric roundoff

Use θ=2 atan(t) and φ=2 atan(tv) as in inverse_disk.md. Relative
to the first contact choose the angular lifts

    A=0,   B=−2θ,   C=−π−θ+φ.

The three positive gaps AB, AC, BC are 2θ, π+θ−φ and π−θ−φ.
The sample parameters x,y give the same expressions with angles
θ′ and φ′. Set

    g(t,v) = t(1−v)/(1+t²v),
    h(t,v) = t(1+v)/(1−t²v),   j(t) = 2t/(1−t²),
    D(z,u) = ((z−u)/(1+zu))².

These are respectively the tangents of (θ−φ)/2, (θ+φ)/2 and θ,
followed by an upper bound for (atan z−atan u)² on the nonnegative
axis. Write a,b,c₀ for the sample weights at A,B,C. One quarter of
the pairwise variance is bounded above by

    4ab D(t,x) + ac₀ D(g(t,v),g(x,y)) + bc₀ D(h(t,v),h(x,y)).

For a second bound reflect the sample, exchange the roles of A and
C and reset the first angle to zero. The new B is −π+θ′+φ′, and
the AC gap is unchanged. Replace the first and last terms by

    bc₀ D(j(t),1/h(x,y)) + ab D(h(t,v),1/j(x)).

Indeed atan(1/z)=π/2−atan(z) for z>0. All sample parameters here
are positive. For a rectangular enclosure use the maximum of D at
the two extreme values of its varying argument. Both h and j are
increasing in their parameters and g increases in t and decreases
in v on this domain.

## Replay

Run python3 -B inverse_contact_angles.py. Reprice 21 distinct points
from the three focused families at S and round each maximum down
to trillionths. Cover [3/10,17/40] × [9/10,1], alternating vertical
and horizontal bisection. Discard a box when its lower left corner
already violates (3−t²)t²v≤1−3t², the shortest-gap condition, by
monotonicity. On each other box try both variance estimates and
the antipodal midpoint estimate of inverse_contact.md, now at S.
The latter uses g at the lower right corner. The separate 17 panels
outside this rectangle keep their uniform comparisons. No Lean claim
for the contact calculation.

The combined replay passed with 49 retained leaves, the least
certified floor above .452640014899. The unreflected variance
estimate with the antipodal test stalls below .45262 in the
upper right. For example, the earlier search with six points at
heights .9 and .95 left part of [.416,.417] × [.964,.966]
unresolved. Adding the upper samples and permitting the reflected
ordering resolved this obstruction at .45264.
