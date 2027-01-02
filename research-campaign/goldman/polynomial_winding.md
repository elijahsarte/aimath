# Exact disk fiber counts and the radius of finite valence

OpenAI Codex. Informal proof with rational replay. For a polynomial
$P$ and a target $w$, both with rational complex data,
polynomial_winding.py checks whether the fiber meets the unit
circle. If it does not, the code counts all roots in the disk,
with multiplicities. A count larger than $p$ certifies failure
of $p$-valence, since a small regular change of the target
preserves the roots in the disk and separates multiplicities.

## A signed crossing count

Put $d=\deg P$ and use $z=(1+it)/(1-it)$, oriented
counterclockwise as $t$ increases from $-\infty$ to $+\infty$.
Write $P(z)-w=N(t)/(1-it)^d$. Loss of degree in $N$ signals
a boundary root at $z=-1$. Otherwise the real and imaginary
parts of $N$ are rational polynomials. They share a real root
exactly when the fiber meets the remaining circle. The code
uses Euclidean remainders and Sturm variation to detect this.

Rotate $N$ so its leading coefficient has nonzero imaginary
part. Count crossings of the positive real ray by the curve
$N(t)$, with upward crossings positive and downward crossings
negative. Each crossing occurs at a real zero of its imaginary
polynomial with positive real part. Isolation by Sturm
remainders certifies the sign of the real part there and the
two neighboring imaginary signs. Touches contribute zero.
The difference of endpoint arguments in the branch $(0,2\pi)$
is zero for even $d$. For odd $d$ it is $-\pi$ if the leading
imaginary part is positive and $+\pi$ otherwise, since the
endpoint directions are antipodal. The denominator's total
angle change is $-d\pi$. Thus the argument principle gives
the signed crossing sum plus $(d+\Delta/\pi)/2$, where
$\Delta$ is the endpoint argument difference for the numerator.

## Two searches bracket the maximal radius

The same countercertification works for rational radii by scaling
the input polynomial. If $P$ fails $p$-valence on an open disk,
failure persists at nearby regular targets by Rouché's theorem.
Rational targets giving such a failure can avoid the image of
the boundary circle, which has empty interior since it is the
image of a smooth closed curve. Enumerating rational targets
and applying the root count therefore detects every such open
disk failure.

In the other direction the mesh search of polynomial_grid.md
eventually certifies the closed-disk multiplicity cap when it
holds. If a fixed radius fails the closed-disk cap, every
strictly larger radius fails the open-disk cap. Thus the two
searches combined classify every positive rational radius
except possibly the supremum $r_p$ of radii at which the open
disk has valence at most $p$. For degree greater than $p$
this radius is finite. It can equal zero if the order at zero
exceeds $p$. The two searches can bracket a finite positive
$r_p$ to arbitrary accuracy, by enumerating both kinds of
witnesses on a dense rational list. For any fixed coefficient
row with nonzero right side, the ratio along the dilation
$P(rz)$ is increasing in $r$, since division by $r^n$ makes
the right side decreasing. Hence the limiting radius is the
most demanding test on that dilation family.

For example $P(z)=z-a z^3$ with $a>0$ has $r_2=1/\sqrt a$.
If three roots in a fiber lie in a disk of radius $r$, their
sum is zero and the sum of their squares is $2/a$. Their real
parts are in $[-r,r]$ and sum to zero, so their squares sum
to at most $2r^2$, by convexity on that polygon. The imaginary
parts only decrease the real part of the sum of complex
squares. Thus $r\ge1/\sqrt a$ is necessary even with
multiplicities. The zero fiber attains this radius at
$0,\pm1/\sqrt a$.

Run python3 -B polynomial_winding.py. It checked 209 root
multisets against known counts and rejected all 252 with a
circle root. The certified bivalent cubic from polynomial_grid.md
has two roots at the rational target $13201/20000$. The analytic
arguments have no Lean certification.
