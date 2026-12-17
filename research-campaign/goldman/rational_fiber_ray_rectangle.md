# Exact two-parameter neighborhood of the ray disks

This certificate extends the fixed-endpoint forbidden-disk calculation
to a small target rectangle. Fix

```
(a1,a2,a[n-1],a[n]) = (-1, -1/2+i, 1/2-i/2, 1+i/2)
lambda(t,u) = t(1-2i)+u
1/4 <= t <= 3/8,       -1/1000 <= u <= 1/1000,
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
`M` is strictly positive. The minimum and maximum coefficients in each
family are:

| Polynomial | Minimum Bernstein coefficient | Maximum Bernstein coefficient |
| --- | ---: | ---: |
| `A` | `-937999/1000000` | `-136531/250000` |
| `Delta` | `582088961/62500000000` | `348341624001/1000000000000` |
| `K` | `292656625999/1000000000000` | `12590624957/31250000000` |
| `C` | `15002413160690709/15625000000000000` | `1762251493403189001/1000000000000000000` |
| `M` | `59623146644864415850849/976562500000000000000000000` | `37858790089523078139435560001/1000000000000000000000000000000` |

Since tensor Bernstein basis functions are nonnegative and sum to one,
these are strict sign certificates throughout the closed rectangle.
Thus `A<0`, `Delta>0`, `K>0`, `C>0`, and `M>0` everywhere. Completing
the square gives forbidden-disk center `c=-conj(L)/K` and radius
`r=sqrt(M)/K`; the determinant is strictly negative in its open disk.
Together with `A<0` and `Delta>0`, this means the leading block is
strictly negative definite throughout each disk, so under the assumed
Schur-Cohn valence criterion any 2-valent polynomial must have its
`w=a[n-2]` outside the union of these disks.

The certificate also gives uniform overlap estimates. The largest
Bernstein coefficient of `K` is less than `41/100`, and the smallest
coefficient of `M` divided by that upper bound squared is greater than
`1/3600`; hence every disk has `r>1/60`. Exact coefficientwise
absolute-value bounds on the rectangle give

```
|L| < 5,  |dL/dt| < 20, |dL/du| < 8,
|dK/dt| < 10, |dK/du| < 2, K > 1/4.
```

Differentiating `c=-conj(L)/K` yields `|dc/dt|<1000` and
`|dc/du|<1000` (the exact computed upper bounds are printed by the
replay). If two parameter pairs differ by at most `1/100000` in each
coordinate, their centers differ by less than `1/50`, while their
radii sum to more than `1/30`. Their disks therefore overlap strictly.
Any two parameter pairs in the rectangle can be joined by an
axis-parallel path and partitioned into such short steps. The union of
all disks over this two-dimensional parameter set is consequently
connected. In addition, `C>0` implies `|c|^2-r^2=C/K>0`, so `w=0`
stays outside every disk throughout the rectangle.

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
