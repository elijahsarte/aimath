# A common linear functional on two odd exterior maps

OpenAI Codex. Informal theorem with exact rational checks.
For normalized univalent disk maps g,h, complex b, P(0)=0,
deg P≤floor(.493p) and p≥31000, all Goodman rows hold for
P(g)+b h^p. They are strict when P is nonzero. This holds
without assuming a valence bound on the sum.

## The next odd coefficient

Use F(Z)=Z+Σ bⱼ Z^(−j), A and D as in separated_strip.md.
For (s,c) equal to (1,A) or (t,D), the function sF(Y/s)
omits sc. The univalent odd exterior map

    sqrt(sF(Y²/s)−sc)

has coefficients at orders −1,−3,−5 equal to

    −sc/2,   s² e/2,   s³ f/2,

where e=b₁−c²/4 and f=b₂+ce/2. These follow by squaring.
Hence the area theorem gives

    3|e|²+5s²|f|² ≤ (4−s²|c|²)/s⁴.

For either pair and any complex λ, Cauchy applied to
(1−λc/2)e+λf gives

    |4(b₁+λb₂)−c²|
      ≤ (4/s²) sqrt((4−s²|c|²)V(s,c)/3),

    V(s,c)=|1−λc/2|²+3|λ|²/(5s²).

The same center 4(b₁+λb₂) works in both inequalities.

## A quadratic bound on the height

Set U=|D|²≤R², y=|Im D| and k=.35t. Take λ of modulus
k purely imaginary with Re(λD)=ky. Then

    V(1,A)=1+k²(A²/4+3/5),
    V(t,D)=1−ky+k²(U/4+3/(5t²)).

Use the triangle inequality for A²−D² and retain the square
root in the A term. In the D term apply

    4 sqrt(TV/3) ≤ T/d + 4dV/3

to T=4−t²U with d≥1. Since Re(A²−D²)=A²+2y²−U,
the resulting coefficient of U on the right is nonnegative.
Use U≤R² to conclude

    y² + 2v y ≤ h,    v=dk/(3t²),

    h = 2/(dt²)+(1−1/d)R²/2−A²/2
        +2 sqrt((4−A²)V(1,A)/3)
        +2d(1+k²(R²/4+3/(5t²)))/(3t²).

Use d=3/2 below t=.75 and d=1 otherwise. The product
(4−x)(1+k²(x/4+3/5)) has derivative −1+k²(2/5−x/2)<0
for x≥0. Thus evaluating h at the left endpoint of an A
cell bounds it throughout. Enclose both square roots upwards
to bound y by sqrt(h+v²)−v. The disk inflation to account
for the cell midpoint is done separately.

## Contour certificate

Use q=floor(.493p), m=floor(q/4) and N=q+4m≤.986p. The
eighteen intervals are those of separated_492.md with the
new right endpoint. The third contour is always t=.80.
Choose the fourth contour t=.72 for cell midpoint at least
1.68 and t=.67 otherwise. The rational table verifies both
choices on [.133,.197]. Use the new strip height in all
boundary checks. The geometric bound (R+2)³<5.3 L³ leaves
the price test 12 p^(5/4) (.9995)^p < 1 unchanged. The
inversion, hit probability, convexity and strictness arguments
of separated_492.md then apply.

Run python3 -B separated_493.py. Exact checks passed for 80
walk identities, 38 endpoint prices, 119 cells and 3466
Bernstein leaves. An initial interpolation using the older
proposals below A=1.18 failed at A=.84 on t=.01. The 66
knots include replacements on that range. Only the exact
tests enter the proof. No Lean promotion.
