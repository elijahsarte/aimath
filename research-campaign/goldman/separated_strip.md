# Joint area and strip bounds on the reciprocal map

OpenAI Codex. Informal theorem with exact rational checks.
For normalized univalent g,h on the disk, complex b, P(0)=0,
p≥25000 and deg P≤floor(97p/200), every Goodman row holds for
P(g)+b h^p. Each row is strict when P is nonzero. No valence
hypothesis on the sum is required. When g=h its nonconstant
instances are at most p-valent.

## Use two powers in the area theorem

Write a for the second coefficient of g, A=|a|, and rotate the
domain and range of the exterior function 1/g(1/Z)+a so that
it omits A and is still normalized at infinity. Thus

    F(Z)=Z+Σ b_j Z^(−j),    F(Z)^2=Z²+2b₁+Σ c_j Z^(−j).

For complex λ,μ the generalized area inequality gives

    Σ j |λ b_j+μ c_j|² ≤ |λ|² + 2|μ|².

Indeed on the circle |Z|=ρ>1 integrate the signed area of the
image of its parametrization under λF+μF². It is nonnegative
since F maps that circle to a positively oriented Jordan curve
and the area integral of the squared modulus of the derivative
of w↦λw+μw² inside that curve is nonnegative. Orthogonality gives
the stated inequality with factors ρ^(−2j) on the left and
ρ²,ρ⁴ on the right. Let ρ decrease to one.

For |Z|=1/t put D=F(Z) and S=−log(1−t²). Applying Cauchy to the
Laurent tails and optimizing λ,μ by Euclidean duality gives

    |D−Z|² + |D²−Z²−2b₁|²/2 ≤ S.

Since |b₁|≤1, any proposed R>1/t with R²>1/t²+2 such that

    (R−1/t)² + (R²−1/t²−2)²/2 > S

forces |D|<R by reverse triangle inequalities. This improves
the first-power radius at all six interior contours below. The
outermost contour retains |D|≤2/t from separated_radial.md.

## A transverse constraint from two omitted values

If H(Y)=Y+d₁/Y+... is normalized exterior univalent without a
constant term and omits c, the odd exterior map sqrt(H(Y²)−c)
is univalent. Choose the branch asymptotic to Y by taking a
square root of (H(Y²)−c)/Y² on the exterior disk including
infinity. Equal values require equal squares of the arguments
and oddness rules out opposite arguments. The coefficients at
orders −1 and −3 are −c/2 and (d₁−c²/4)/2. The area bound gives

    |c|² + 3|d₁−c²/4|² ≤ 4,
    |4d₁−c²| ≤ 4 sqrt((4−|c|²)/3) ≤ 16/3−|c|².

The last line uses the tangent at |c|²=8/3. Apply it to F with
omitted value A, then to tF(Y/t) with omitted value tD. The
second omission follows by injectivity since tZ is on the unit
circle. The second d₁ equals t²b₁. Subtract and bound to obtain

    A² + 2(Im D)² − |D|² = Re(A²−D²)
        ≤ 16(1+t^(−2))/3 − A² − |D|².

Hence |Im D|²≤8(1+t^(−2))/3−A². The rotated reciprocal w=D−A
lies in the intersection of this horizontal strip and the disk
of radius R centered at −A.

## Applying the quartic test

Use the construction of separated_quartic.md with q=floor(.485p),
m=floor(q/4), N=q+4m≤.97p, u=.69, W=u(1+u), β=(1+u)/u and inverse
radius r=.8586. The common quartic B and lower bound M>1/2 for
each A cell obey the same inverse-circle and coefficient tests.
For the outer estimate |w|⁴ |B(w)|≤L⁴ M use the following data.

| i/p | t | R | L |
|---|---:|---:|---:|
| [0,.085] | .9999 | 2.0003 | 2.3180 |
| [.085,.16] | .74 | 2.1152 | 2.4436 |
| [.16,.31] | .56 | 2.3509 | 2.7017 |
| [.31,.56] | .38 | 3.0123 | 3.5702 |
| [.56,.76] | .22 | 4.7655 | 6.5733 |
| [.76,.886] | .105 | 9.6289 | 20.4114 |
| [.886,.97] | .04 | 25.0401 | 116.30 |

The script centers the disk at the negative cell midpoint,
inflates R by the half-width, and uses the left endpoint of
the cell for the strip width. Bernstein checks bound the
polynomial modulus on the resulting boundary. Where the strip
cuts the circle the two surviving arcs are parametrized by
real part, with the remaining horizontal segments treated
using the squared strip height. Both arcs and segments are
extended outwards by rationally enclosing the intersection
abscissas. Real coefficients give conjugate symmetry. The
maximum principle now gives the bound on the whole region.

Since W/(W−1)<8, (R+2)/L<2 and q−4m≤3, the geometric factor
in separated_quartic.md becomes 64. The inverse Parseval factor
is below 21. Hence with s=i/p it suffices as in separated_contours.md
that

    8064 p^(3/2) ((β/4)(WL)^.485 t^s exp(I(s)))^p < 1.

The base is below .999 by convexity of its logarithm and
comparison at both endpoints raised to power 1000. The check
at p=25000 and decreasing adjacent ratio suffice.

Run python3 -B separated_strip.py. The exact tests passed all
14 endpoints and 100 cells with 200,173,156,146,143,106,100
outer Bernstein leaves and 100 inverse leaves. The proposed
quartics came from a numerical angular search. Only the
rational tests enter the proof. No Lean promotion.
