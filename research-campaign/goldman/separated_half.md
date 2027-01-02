# Half the valence parameter by a directional Loewner estimate

OpenAI Codex. Informal theorem with exact polynomial and rational
checks. For p≥32600, normalized univalent disk maps g,h, arbitrary
complex b and P(0)=0 of degree at most floor(p/2), all Goodman rows
hold for P(g)+b h^p. They are strict when P is nonzero. The argument
does not require a valence hypothesis on the sum.

## Angle versus radial loss

Write a for the second coefficient of g, F(Z)=1/g(1/Z)+a,
D=F(Z), |Z|=1/t, R=t+1/t and δ=R−|D|. First rotate so that D
is nonnegative real. Under normalized rotation F and a rotate
together. Follow separated_loewner.md with its external input,
the classical radial Loewner–Kufarev representation. Define

    J(r)=(1+r)²/(4r),   K(s)=J(t) exp(s)+.13.

We prove for each d≥1 with λ=J(t)d+.13 that

    |Im a| ≤ λδ + 3/(2d) + [J(t)log d+.13(1−1/d)]/λ.       (1)

At a driving atom κ=u+iv let κ exp(iψ)=x+iy as in the disk
calculation, and put h₀=1+r²−2rx. The scaled support loss
exp(s)h₀(−B′−Re C′) at this atom is

    b₀−Pu−Qv,    b₀=(1+r)(1+r−2rx),
    P=(1+r)((1+r)x−2r),     Q=(1−r)² y.

Indeed the scaled center derivative is κ times P−iQ. Direct
expansion gives b₀²−P²=E y², E=(1+r)²(1−r)(1+3r). Using
u²+v²=1 and completing squares first in u and then in y gives

    2(b₀−Pu−Qv) ≥ E y²/b₀ + b₀ v² − 2(1−r)²yv
                    ≥ b₀ v² [1−(1−r)⁴/E].

The coefficient is positive. Hence (b₀−Pu−Qv)/h₀ ≥ v²/H with

    H=2h₀ E/[b₀(E−(1−r)⁴)]
      ≤ (1+r)/(1+3r) · [2+(1−r)³/(2r(r²+r+2))]
      ≤ J(r)+.13 ≤ K(s).

For the first inequality h₀/b₀ is maximal at x=−1. Clearing
the next inequality and removing a factor r leaves the positive
polynomial 1−9r+2r²+139r³+75r⁴, checked on [0,1]. For the last
inequality the equation for r gives

    (log J(r))′ = (1−r)/(1+r) Re p(w,s) ≤ 1

by the atom bound Re p≤(1+r)/(1−r). Average over the driving
measure. The integral of −B′−Re C′ is at most δ by the center
and radius limits, since Re C(0)≤(1−t)/t. We conclude

    ∫₀^∞ exp(−s) mean(v²)/K(s) ds ≤ δ.

On the other hand |Im a|≤2∫ exp(−s) mean(|v|) ds. For s≤log d
bound 2|v|−λv²/K(s) by K(s)/λ. For s≥log d its maximum on
|v|≤1 is 2−λ/K(s)≤2−d exp(−s). The latter bound integrates
with weight exp(−s) to 3/(2d). This proves (1).

## Contour enclosures

Rotate back so that a has nonnegative real value A. In any
shell R−e≤|D|≤U, A>0, the transverse coordinate |Im D| is
at most U/A times the least right hand side of (1) with δ=e.
This follows by invariance of the angle between a and D.
The case D=0 has transverse coordinate zero.

Use separated_493.md for an additional strip bound with the
three choices of d in separated_494.md, now using the exact
R. In a cell of half-width Δ centered at a₀, evaluate the
upper bounds with A=a₀−Δ, enclosing square roots upwards.
Inflate each disk of radius U to radius U+Δ about −a₀ to
cover w=D−A. Keep the smaller strip half-height. Try the
whole disk with the original strip first. Where necessary
use the shells of separated_half.py, with remaining interior
disk tested under the original strip. Bounds for log d use
positive Taylor sums for the exponential.

The script proposes one quartic B per cell by interpolation
of the table, and checks the inverse circle exactly as in
separated_491.md. Let M>1/2 be the resulting lower bound.
On each scaled boundary it verifies

    |w|⁴ |B(w)| ≤ L⁴ M.

Radii and half-heights are rounded up in units of 1/S with
S=10⁸. For W₀=Sw the Horner recursion reduces S⁵ B(w) to
uW₀+v using W₀²=2Re(W₀)W₀−|W₀|². The comparison squares
the modulus and multiplies through by S¹⁸. Circle arcs
and horizontal segments use the parameterizations of
separated_strip.md. Bernstein subdivision uses integer
coefficients scaled by the degree factorial and then a
common positive power of two on each half.

## The endpoint p/2

Take q=floor(p/2) and **m=floor((q−1)/4)**. Thus 1≤q−4m≤4
and the residue cutoff q+4m is strictly below p even for
p divisible by eight. Taking floor(q/4) without this change
would allow the term b h^p to enter. Use the convolution
bound of separated_stopping.md and the walk constants of
separated_492.md with the same W,β. Since (R+2)⁴<10L⁴,
the vector factor for |w|≥2 is at most 1.11·10 (WL)^q,
and the smaller inputs retain their previous bound.

Use the 18 contours in the code with the alternate fourth
contour when a₀≥1.68. Both endpoints of every interval for
s=i/p satisfy

    (β/4)(WL)^(1/2) t^s exp(I(s)) < .9995,

where I(s)=(1+s)log(1+s)+(1−s)log(1−s), continuously
extended to 1. Use convexity between endpoints. Thus by
the binomial supply and cost comparisons of separated_poly.md
and separated_filter.md it suffices to check

    22 p^(5/4) (.9995)^p < 1.

The fourth power is below one at 32600 with decreasing
adjacent ratio. As before, P=0 follows separately from
the univalent coefficient estimate.

## Verification

Run python3 -B separated_half.py. Exact Python passed 80 walk
identities, 38 endpoint comparisons, four positivity leaves
for the directional polynomial, 115 cells and 13712 Bernstein
leaves including the inverse tests. A crude square root fit
for the angular loss failed numerically around A=1.50. The
proposals were obtained by numerical search, with the proof
depending on the exact replay. No Lean claim about the angle
estimate or the Goodman theorem.
