# Exact two-parameter neighborhood of the ray disks

This certificate extends the fixed-endpoint forbidden-disk calculation
to a small target rectangle. Fix

```
(a1,a2,a[n-1],a[n]) = (-1, -1/2+i, 1/2-i/2, 1+i/2)
lambda(t,u) = t(1-2i)+u
1/4 <= t <= 3/8,       |u| <= 11556473/819200000,
```

where `t,u` are real. The image is a parallelogram with nonempty
interior in the complex target plane. This is still one endpoint tuple;
it does not give a result for arbitrary endpoints or all targets.

For the leading 3-by-3 Schur-Cohn block, write
`det B(w)=K|w|^2+2 Re(Lw)+C`, `M=|L|^2-KC`, and let `A` and `Delta`
be its first and second leading principal minors. The script
`rational_fiber_ray_rectangle.py` expands these expressions as exact
rational bivariate polynomials in `(t,u)` and computes tensor-product
Bernstein coefficients on the stated rectangle. Every coefficient of
`A` is strictly negative; every coefficient of `Delta`, `K`, `C`, and
`M` is strictly positive. The exact replay checks these coefficient
margin inequalities:

```
max Bernstein(A) < 0
min Bernstein(Delta) > 1/10^11
1/4 < min Bernstein(K) <= max Bernstein(K) < 41/100
min Bernstein(C) > 1/2
min Bernstein(M) > 1/10^22
min Bernstein(M)/(max Bernstein(K))^2 > 1/10^22.
```

For example, the smallest `M` Bernstein coefficient is exactly
`85432722018850373326767901658753950002793532466106663638194296689649/136112946768375385385349842972707284582400000000000000000000000000000000000000000000000000`.
Since tensor Bernstein basis functions are nonnegative and sum to one,
these strict inequalities hold throughout the closed rectangle. Thus
`A<0`, `Delta>0`, `K>0`, `C>0`, and `M>0` everywhere. Completing
the square gives forbidden-disk center `c=-conj(L)/K` and radius
`r=sqrt(M)/K`; the determinant is strictly negative in its open disk.
Together with `A<0` and `Delta>0`, this means the leading block is
strictly negative definite throughout each disk, so under the assumed
Schur-Cohn valence criterion any 2-valent polynomial must have its
`w=a[n-2]` outside the union of these disks.

The certificate also gives uniform overlap estimates. From
`min(M)/(max(K))^2 > 1/10^22`, every disk has `r>1/10^11`. Exact
coefficientwise absolute-value bounds on the rectangle give

```
|L| < 5,  |dL/dt| < 20, |dL/du| < 8,
|dK/dt| < 11, |dK/du| < 3, K > 1/4.
```

Differentiating `c=-conj(L)/K` yields `|dc/dt|<1000` and
`|dc/du|<1000` (the exact computed upper bounds are printed by the
replay). If two parameter pairs differ by at most `1/10^14` in each
coordinate, their centers differ by less than `2/10^11`, while their
radii sum to more than `2/10^11`. Their disks therefore overlap
strictly.
Any two parameter pairs in the rectangle can be joined by an
axis-parallel path and partitioned into such short steps. The union of
all disks over this two-dimensional parameter set is consequently
connected. In addition, `C>0` implies `|c|^2-r^2=C/K>0`, so `w=0`
stays outside every disk throughout the rectangle.

The original width sweep `epsilon=1/n` for
`n=(2000,1000,500,200,100,50,20,10)` passed through `n=100` after
using the present looser derivative and smaller radius bounds. At
`n=50,20,10`, the full-rectangle Bernstein test found negative
coefficients for `Delta` and `M`; this is a failure of this certificate,
not proof that either polynomial is negative somewhere. Rational
bisection selected the near-boundary successful width
`epsilon=11556473/819200000`. At the upper test
`epsilon=924517849/65536000000`, the `(9,10)` Bernstein coefficient of
`M` is negative and, more decisively, the actual corner pivot is
`Delta(3/8,epsilon) = -1285859758742594087342330130586399/18446744073709551616000000000000000000000000`.
Thus any symmetric target rectangle at least this wide contains a
target where the required `Delta>0` pivot fails. The selected successful
width is about 14.1 times the original `1/1000` width and is within
`9/65536000000` of this explicit upper obstruction. No claim is made
about the exact supremal width inside this narrow gap.

The requested subdivision check at `epsilon=1/50` split `u` into 2, 4,
and 8 slabs, with both one and two `t` slabs. All six layouts retain
the exact negative corner value
`Delta(3/8,1/50)=-6874919/1600000000`; subdivision cannot restore the
strict positive pivot on the full rectangle. In each layout `K` and
`C` Bernstein coefficients remain positive, while the `M` coefficient
minimum remains negative (its exact value depends on whether `t` was
split). The center remains defined since `K>=28687659/100000000`; exact
absolute-value estimates still give `|dc/dt|<673` and `|dc/du|<151`.
However, no global valid forbidden-disk radius/overlap bound follows:
the `Delta` pivot fails at the corner, and the subdivided `M`
Bernstein lower bounds are negative. These coefficient failures alone
would only be certificate failures; the exact negative `Delta` corner
is the genuine obstruction for this selected leading-block argument.

`python3 -X utf8 rational_fiber_ray_rectangle.py` recomputes the
bivariate formulas, all Bernstein coefficients, bounds, and exact
kernel comparisons at five boundary/interior parameter samples. At
each sample it checks that the disk center gives a negative-definite
full kernel with inertia three. This is exact Python evidence for the
algebra and interval certificate, not Lean certification. The
Schur-Cohn criterion remains an assumed mathematical input. The result
is only a necessary-condition exclusion on the indicated disk union
for this fixed endpoint tuple and target parallelogram; it neither
establishes 2-valence outside that union nor solves a general p=2
coefficient problem.
