# Using the remaining coefficients above half degree

OpenAI Codex. Informal theorem. For p≥37000, normalized univalent
disk maps g and h, complex b and a polynomial P vanishing at zero
of degree at most floor(251p/500), all Goodman rows hold for

    P(g)+b h^p.

They are strict when P is nonzero. The argument does not require
a valence hypothesis on the sum.

## A seventh-degree filter and unused powers

Use the residue and upper triangular convolution of separated_filter.md,
with u=.66, W=u(1+u), β=(1+u)/u and

    q=floor(.502p),  m=floor((p−1−q)/7),  N=q+7m.

Thus N<p and the excess e=q−7m satisfies 0≤e≤.004p+7. Indeed
e=2q−p+ρ with 1≤ρ≤7. For each second-coefficient cell of
separated_half.md, replace the quartic by a degree at most seven
polynomial B with B(0)=1. The filter is B raised to the power m.
Write M for the lower bound on |B| at radius 1/W. We require

    M>1/3,   Re B>0 on that circle,   Σ|Bⱼ|<3.

The real-part condition holds throughout the disk by harmonicity.
This ensures the analytic inverse needed for the squared-norm
argument of separated_stopping.md even though the stronger absolute
coefficient bound used in separated_491.md need no longer hold.

For each assigned contour t set R=t+1/t. With |w|=x as in
separated_half.md, the new boundary certificate gives

    x⁷ |B(w)| ≤ L⁷ M,   L>2.

For x≥2 the Euclidean norm of the powers (Wx)ʲ, 1≤j≤q, is at
most 1.13 (Wx)^q by the geometric sum. Multiplying by (|B|/M)^m
and using x≤R+2 gives at most

    1.13 (WL)^q (x/L)^e ≤ 1.13·66 (WL)^(.502p) V^(.004p),
    V=max(1,(R+2)/L),

where V⁷<66 at all nineteen contours. For 1≤x<2 replace 1.13
by 3 and use x<L. For x<1 the same expression before estimation
is bounded by 3 W^q 9^m ≤ 3 (WL)^q. Thus the displayed bound
works uniformly.

## Comparing prices

Use the same eighteen intervals in i/p as in separated_half.md.
They include an alternate contour for the fourth interval when
the midpoint is at least 1.68. At each endpoint s the rational
test after taking the thousandth power verifies

    (β/4) (WL)^.502 V^.004 t^s exp(I(s)) < .9995,

with I as in separated_half.md. Convexity gives the inequality
on each interval. At a=1/β the walk mass from separated_492.md
is below .716 for n≥5. The resulting Fourier bound is still
.96 n^(−1/4) for the Euclidean norm. Apply the cost and supply
comparison of separated_stopping.md. It suffices that

    150 p^(5/4) (.9995)^p < 1,

since 2(1+β/(2p))·.96·1.13·66 < .99·150. The fourth power
test at p=37000 and the adjacent ratio establish this for all
larger p. As before P=0 uses the univalent coefficient estimate.

## Exact checks

Run python3 -B separated_502.py. It reuses the angular support
and strip bounds of separated_half.md, retaining the scale
U=10⁸ for radii and coordinates. Interpolate the table of
seven coefficient proposals at each midpoint and round in
units of 1/S with S=10¹⁴. The analogue of the earlier Horner
calculation reduces U⁷ S B(w) to a linear function of Uw.
After squaring and multiplying by |Uw|¹⁴, the bound to test
is L¹⁴ M² S² U²⁸. For the real-part test use the recurrence

    wʲ⁺¹+conj(w)ʲ⁺¹ = 2 Re(w) [wʲ+conj(w)ʲ]
                         − |w|² [wʲ⁻¹+conj(w)ʲ⁻¹].

The rational computations check 38 endpoints, all 3500
rounding classes, 80 walk identities and 157 accepted cells.
The 26780 Bernstein leaves count the outer contours and
the inverse modulus tests. The real-part tests are checked
separately. Numerical trials at .503 with this tilt have
little margin, and with the former tilt u=.69 several fail.
The knot proposals came from numerical optimization and the
argument depends only on their exact checks. No Lean claim.
