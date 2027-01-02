# All analytic rows for a saturated zero with one missing coefficient, p≥3

**Informal theorem.** Let f be analytic in the open unit disk, at most p-valent, p≥3. If the first nonzero term is bₚ zᵖ and bₚ₊₁=0, every Goodman inequality holds strictly. No polynomial hypothesis is needed. The short rows in cones.md and the new tail estimate below prove this restricted theorem. Other initial coefficients and the unrestricted problem remain open.

## Logarithmic energy

Normalize bₚ=1. As in gap.md, there are no further zeros inside. Write

    f=gᵖ,   g=z exp L(z),   L(z)=Σ_{n≥2} lₙ zⁿ.

This representation uses the holomorphic logarithm of f/zᵖ equal to zero at zero. Put M(r)=max_{|z|=r}|g(z)| and U(r)=log(M(r)/r). Then

    Σ n|lₙ|² r^{2n} ≤ 2U(r).

Indeed integrate |g'/g|²=|f'/f|²/p² on ε<|z|<r against planar area. By the change of variables with multiplicity at most p, the integral is bounded by (1/p) times the integral of |w|⁻² over the annulus with upper radius M(r)ᵖ and lower radius εᵖ(1−o(1)). For the lower radius, the maximum principle on 1/f on the source annulus reduces the minimum to either circle, and for small ε it is on the inner circle. The resulting upper bound is 2π log(M(r)/ε)+o(1). Expanding 1/z+L' gives exactly 2π log(r/ε)+πΣ n|lₙ|²(r^{2n}−ε^{2n}). Subtract and pass to the limit.

## Averaging the radius

Write r=exp(−t), t>0. Average the preceding inequality at R=rˣ, x uniform on [δ,1], 0<δ<1/2, using U(R)≤Σ |lₙ|Rⁿ. If mₙ is the average of Rⁿ, adding half the resulting nonnegative difference to the upper bound on U(r) gives

    U(r) ≤ Σ_{n≥2} [(rⁿ+mₙ)|lₙ|−(n/2)m₂ₙ|lₙ|²]
         ≤ Σ_{n≥2} (rⁿ+mₙ)²/(2n m₂ₙ).

Let δ decrease to zero, so mₙ=(1−rⁿ)/(nt) in the limit. This passage is justified by dominated convergence. In fact mₙ²/m₂ₙ≤4/(nt) by the geometric integrals, and r^{2n}/m₂ₙ≤2nt exp(−nt)/(1−exp(−nt)). With q=exp(−x) define

    G(x)=(1−q)/[(1+q)x²] − 2q²/[(1+q)x] + q²/(1−q²).

Direct substitution yields

    U(r) ≤ 2 log(1/(1−r)) − 2r + t Σ_{n≥2} G(nt).                 (1)

## An explicit integral constant

G is decreasing and nonnegative with G(0+)=1 and limit zero at infinity. For the sign of the derivative, multiply −G'(x) by x³(1−q²)² exp(5x)/2. The resulting expression is

    exp(5x)−2exp(4x)+2exp(2x)−exp(x)
    −x[exp(4x)−exp(3x)−exp(x)+1]
    −x²[2exp(3x)−3exp(2x)+1]+x³exp(3x).

Its Taylor coefficients through degree seven are nonnegative by direct calculation. At degree n≥8 the coefficient times n! equals

    5ⁿ−(2+n/4)4ⁿ + n(n−1)(n−8)3^{n−3}
    + 2·2ⁿ−1+n·3^{n−1}+n+3n(n−1)2^{n−2}.

The first difference is positive by induction from n=8. This proves monotonicity. Therefore the sum with factor t in (1) is at most the integral on the positive axis. The script tail.py proves

    ∫₀^∞ G(x) dx < 1.43.

It uses left endpoints of width 1/100 up to ten, enclosing exp(−1/100) by consecutive Taylor sums, then rounding its powers outwards. Since each of the first two terms defining G decreases with q and the last increases, these give upper bounds at every endpoint. The tail is bounded by integrating 1/x² and exp(−2x)/(1−exp(−20)) for x≥10.

Consequently for 19/20≤r<1,

    M(r) ≤ A r/(1−r)²,      A=313/500,

since exp(1.43−1.90)<A.

## Recovering the correct coefficient exponent

Write H=exp(pL/2)=Σ hᵢ zⁱ and F(r)=Σ |hᵢ|² r^{2i}, so f=zᵖ H². Using change of variables once more,

    ∫_{|z|<r} |f'|²/|f| ≤ 2πp M(r)ᵖ,

as the area integral of 1/|w| on a disk of radius M(r)ᵖ is 2π M(r)ᵖ. On the other hand the integrand is |z|^{p−2}|pH+2zH'|² off zero, and series integration gives 2πΣ(p+2i)|hᵢ|² r^{p+2i} for the integral. Hence

    (rᵖ F(r))' ≤ p M(r)ᵖ/r.

Let m=2p−1, r₀=19/20 and r≥r₀. By Parseval F(r₀)≤(M(r₀)/r₀)ᵖ. Integrating from r₀ to r and bounding the factor u^{p−1} in the integrand by r^{p−1} gives

    F(r) ≤ Aᵖ (1−r)^{−m} [20 (20(1−r))ᵐ + p/(mr)].             (2)

The absolute coefficient |b_{p+j}| times rʲ is at most F(r) by Cauchy on the circle.

## Comparison with the Goodman multiplier

It remains to consider j≥100p by cones.md. Set r=j/(j+m). The Goodman multiplier D=binom(j+m,m) satisfies

    D rʲ(1−r)ᵐ ≥ mᵐ exp(−m)/m!.

Indeed log of the product ∏_{i=1}^m(1+i/j) dominates the integral of log(1+x/j) from 0 to m, equal to (j+m)log(1+m/j)−m. For p=3 use r≥60/61 in (2). Then A³ times the bracket is strictly below 5⁵ exp(−5)/5!. For p≥4 we have r≥50/51 and m≥7, and the bracket is bounded by

    C=20(20/51)⁷+(4/7)(51/50).

Concavity of log gives log(m!)≤∫₁ᵐ log x dx + log(m)/2 by the trapezoidal rule. Thus mᵐ exp(−m)/m!≥1/(e√m). The comparison C Aᵖ e√(2p−1)<1 holds at p=4 and persists since (9/7)A²<1. These scalar comparisons use exact arithmetic in tail.py.

Run python3 -B research-campaign/goldman/tail.py and cones.py for the numerical certificates. The analytic proof has not been formally checked in Lean.
