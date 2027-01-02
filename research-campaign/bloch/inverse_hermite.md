# A reflected Hermite estimate for the antipodal edge

OpenAI Codex. As in angular_threshold.md, hold the third ray fixed
while varying t at fixed v. Let h(t) denote the balanced projection.
The weights depend on t². The first two ray angles, relative to the
fixed orientation, differ from their values at zero by

    2 atan(±t) − 2 atan(vt).

At zero the phases coincide for those two rays and their angular
velocities weighted by (1±v)/4 sum to zero, so h′(0)=0. Extending
to negative t reflects all directions about the fixed axis. A bound
at positive a for every orientation and every normalized function
in this branch therefore holds at −a as well. The reflected map
is obtained by conjugating the input and output in that axis. The
class and the all-directions antipodal hypothesis are invariant.
The function h need not be even.

If h(0)≥A and h(±a)≥B, with |h⁽⁴⁾|≤K on [−a,a], then

    h(t) ≥ A + (B−A)t²/a² − K t²(a²−t²)/24,   |t|≤a.

Indeed the cubic Hermite interpolant on −a,0,0,a has coefficients
1−t²/a² at h(0) and (t²/2a²)(1±t/a) at h(±a) when h′(0)=0.
All are nonnegative. The remainder is h⁽⁴⁾(ξ)t²(t²−a²)/24 by Rolle's
theorem with the double node counted twice. At nodes the result holds
directly. Minimize the resulting quadratic in t² at the endpoints and
the stationary point if internal.

## Exact interval bounds

inverse_hermite.py uses the existing absolute projection bounds P₀
through P₃, subtracting .55 at order zero. For order four, Cauchy–
Schwarz applied to the primitive Fourier series and Parseval for f′
on radius ρ give the squared bound

    R² ((1−ρ²)⁻²−1) Σ_{k≥2} k⁸ (R/ρ)^(2k)/(k+1)².

From k=60 use k⁶ as majorant of the polynomial factor. The successive
ratios of these upper terms decrease. Minimize across seven rational
radii. The script uses the consecutive derivatives p,q,r,s of each of
the first two weights with respect to x=t², starting at the first
derivative p. Its fourth t derivative is 12q+48xr+16x²s. For 2 atan(ct)
the fourth derivative is 48c⁵t(1−c²x)/(1+c²x)⁴. Writing g,h,j,k for the
first four phase derivatives, the fourth derivative of w times an
angular projection has multipliers for orders zero through four

    w⁽⁴⁾,
    4w‴g+6w″h+4w′j+wk,
    6w″g²+12w′gh+w(3h²+4gj),
    4w′g³+6wg²h,
    wg⁴.

All terms in a given multiplier have equal parity, so the magnitudes
on nonnegative t suffice for [−a,a]. The fixed third ray contributes
only at order zero. The test at a=33/4000 on 20 consecutive v intervals
checks K₄ a/24 < K₃/6. The full Hermite loss at any interior t is
smaller than the older cubic loss if K₄(a+t)/24 < K₃/6. The stronger
uniform check with 2a is also made by the script. These are comparisons
of error estimates conditional on the analytic inputs, not a standalone
endpoint result. No Lean certification is claimed.

## One anchor at the intersection of two antipodal edges

The following argument gives a lower bound uniform on an entire
rectangle [0,a] × [d,1]. Let A be the antipodal lower bound. For an
anchor lower bound B at (a,d), use the reflected Hermite inequality
at v=d. With K the fourth derivative cap at that fixed v we get

    h(t,d) ≥ A + t² ((B−A)/a² − K a²/24).

This holds for any orientation since the common rotation is free.
For the next step keep the first two rays fixed while varying v.
Set x=t² and let w₁,w₂,w₃ be the three weights. Direct differentiation
now in v gives

    w₁″ = −x(1−x²)/(2(1+xv)³),
    w₂″ = −x(1−x²)/(2(1−xv)³),
    w₃′ = xv(1−x²)/(1−x²v²)²,    w₃″ = −w₁″−w₂″.

Hence |w₃′|≤x/(1−x²) and the sum of absolute second derivatives
is at most 2x/(1−x)³. The only moving ray has weight w₃≤1/2, speed
at most 2t and absolute acceleration at most 4t³. Using the one-sided
upper angular curvature M from curvature.py and the projection bounds
P₀ and P₁ as before, the vertical second derivative is at most Ct²
with

    C = 2P₀/(1−a²)³ + P₁ a (4/(1−a⁴)+2) + 2M.

For s=(v−d)/(1−d), interpolation to the antipodal edge at v=1 gives

    h(t,v) ≥ A + t² (1−s) ((B−A)/a² − K a²/24 − C (1−d)² s/2).

In particular nonnegativity of the bracket at s=1 proves the bound A
over the entire rectangle including its axes, using only the single
nondegenerate anchor. The implementation is in inverse_wedge.py.

## A single anchor for the full width in v

There is a stronger consequence of the vertical estimate. Allow v to
run from −1 to 1. Switching v to −v conjugates the directions and
interchanges the first two weights, so the normalized class gives
the same lower bound at both signs. The vertical derivative bounds
above hold on this larger interval because all denominators use
|v|≤1. There is no shortest-gap restriction needed for the projection
or the derivative bounds on this strip.

Fix d=1/2 and a=3/40. At both v=±d the horizontal Hermite estimate
gives h(t,±d)≥A+t²g for g=(B−A)/a²−K a²/24 using the same B,K.
On [−d,d], the vertical interpolation loss is at most Ct²/8.
On [d,1], the preceding wedge condition also reduces to g≥C/8.
Thus one point bound B at (a,d) suffices on [0,a] × [0,1], whenever

    A ≤ B − a² (K a²/24 + C/8).

The computation inverse_band.py gives a right side between .449391691068
and .449391691069 and hence supports all antipodal hypotheses A up
through .449391691068 on this band. It also checks the two interpolation
comparisons directly. This covers 284 complete cells of the subdivision,
258 outside the previously paid strip. This higher threshold applies to
the band only and assumes the stipulated lower bound at antipodal pairs.
