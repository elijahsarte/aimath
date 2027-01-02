# A linear column range by Euler cancellation

**Author: OpenAI Codex. Informal analytic proof with exact checks.**
Let φ be normalized univalent on the unit disk. Fix j≤p<n with j≥1
and n−j≤p/2048. The unique lift P(φ), deg P≤p, which agrees with zʲ
through degree p has nth coefficient bounded in modulus by Goodman's
multiplier for column j. Consequently the full row holds for all lifts
whose first nonconstant term has degree at least n−p/2048.
The domain allows complex coefficients and no lower-row hypothesis.
It is a restriction on lifts and on the column range.

## Removing a singular kernel before estimating coefficients

Write H(z)=φ(z)/z, L=zH′/H, u=φ⁻¹ locally, k=p−j, l=n−p, d=k+l.
The column polynomial is the truncation of u(X)ʲ through degree p.
Its output C at n equals

    [X^p z^n] φ(z)^p u(X)^j /(1−X/φ(z)).

Substitute X=φ(w) in the coefficient residue. This gives

    C = [w^k z^l] H(z)^p H(w)^(−p) z/(z−w) A(w,z),
    A = φ′(w) H(z) / (H(w) Δ(w,z)),
    Δ = (φ(z)−φ(w))/(z−w).

Initially expand in w at fixed z, allowing negative powers of z.
Apply the total Euler operator E=w∂_w+z∂_z to the whole integrand.
It kills z/(z−w), and A(w,w)=1 ensures (EA)(w,w)=0. Hence

    d C = 2p [w^k z^(l−1)] H(z)^p H(w)^(−p) J(w,z),
    J = (A/2) (L(z)−L(w))/(z−w) + (EA)/(2p(z−w)).        (1)

All series on the right are now ordinary Taylor series. A has zero
linear part. Thus J(0,0)=φ₂/2. This formula avoids estimating large
terms of opposite sign separately.

## A norm keeping the first and second variations distinct

Use the slit approximation and inverse flow in singleton_paths.md.
Change the driver sign so that the reference function is Koebe
K=z/(1−z)², and rotate to make φ₂=2μ, 0≤μ≤1. Set η=1−μ.
When η=0 the normalized driver is constant almost everywhere and
the Koebe identity in growing_rows.md applies. For η>0 associate
each complex quantity a to its real Koebe value a₀. Use the norm

    N(a)=max(|a|,|a₀|)+|Re a−a₀|/η+|Im a|/√η.

With componentwise multiplication of pairs it is submultiplicative.
Expand the real difference using Re(ab)=Re a Re b−Im a Im b and
expand the imaginary part by the product rule. Each term is covered
by the product of the two norms. Sum norms coefficientwise for power
series, using total degree in two variables.

We claim H is majorized in this norm by

    M(x)=1+4x+25x²+Σ_{m≥3}(8x)^m.

The linear term has norm at most four. By pair_paths.md the quadratic
term is 4μ²−ν where ν=2∫₀¹ x f(x)² dx, |f|=1 and ∫f=μ.
The norm of 4μ² is at most 12. The ν term has |ν|≤1,
1−Re ν≤8η and |Im ν|≤4√η by 1−Re(f²)≤4(1−Re f) and
|1−ν|²≤2(1−Re ν). This gives 25. For m≥3 the inverse matrix flow
used in growing_rows.md gives reversed paths. A path with
cuts 0=r₀<⋯<r_s=m has absolute mass ∏_{i=1}^s 2(1+r_{i−1})/r_i
because the reversed integration gives prefix sums as denominators.
Summing over cuts gives (2/m)∏_{r=1}^{m−1}(3+2/r), at most Cat(m+1)
by comparison of consecutive ratios (3m+2)/(m+1)≤(4m+6)/(m+3)
for m≥1. The block-maxima argument in singleton_paths.md applies to
either integration order. Thus each path's normalized phase Z satisfies
E|Z−1|²≤2m³η. Its expectation paired with reference one has norm at
most 1+m³+√(2m³). Multiplication by Cat(m+1) gives ≤8^m by the
checks at m=3,4 and consecutive ratios ≤4(5/4)³<8 thereafter.

## Two uniform tail bounds

Put a=3/2048 and R=1/32. Write a subscript ≥b on a series to
restrict to total degree at least b. We use the bounds

    Σ_{m≥2} N(L_m) a^(m−1) < 1/8,
    Σ_{u+v≥1} N(J_{u,v}) a^(u+v) < 1/8.                      (2)

Here are the scalar majorants. Put W=M+xM′. Then Δ and φ′ are
majorized by W. Geometric inversion gives coefficientwise bounds

    L ≺ F=xM′/(2−M),
    A ≺ B=1+(2WM−2−24x)/((2−M)(2−W)).

Indeed the numerator of A−1 vanishes in degrees zero and one.
At R both M,W are below two and B(R)<3. The first bound in (2)
follows from F(a)/a−4. The nonconstant terms from the first part of
J have bound (B(a) F′(a)−4)/2 since dividing a monomial difference
of degree m by z−w produces m monomials. For the second part,
division of a homogeneous polynomial vanishing on the diagonal uses
partial sums of its coefficients. Thus the degree m contribution of
A costs at most m² a^(m−1)/(2p) times the sum of coefficient norms.
For m≥2, m²(a/R)^(m−2)≤4. Since p≥2048, its total contribution
is at most 4a B(R)/(4096 R²). These rational tests are in lift_euler.py.

## Adjacent coefficient ratios

Consider either series Y=H(z)^p or Y=H(−z)^(−p). In both cases
define M_i^* by zY′/Y=p Σ_{i≥1} M_i^* z^i. Then M₁^*=2μ,
and the higher coefficients have the same norms as L_i. For μ≥1/2
put x_m=mY_m/(pY_{m−1}) through m≤d. The corresponding Koebe ratios
are 2±(m−1)/p with the minus sign for the inverse power. Recursion gives

    x_m=2μ+Σ_{i=2}^m M_i^* ∏_{b=1}^{i−1} ((m−b)/p)/x_{m−b}.

Consequently N(x_m−2μ)≤1/8 and N(1/x_m)≤3 inductively.
Indeed N(1/(2μ))=1/μ≤2. The first estimate uses (2) and the
preceding inverse bounds. The geometric series then bounds the
new inverse by 2/(1−2/8)<3, justifying all divisions in both
components. Moreover |x_m|≤(x_m)₀. In fact its real part is
positive, the real deficit is at least (2−1/8)η and its imaginary
part has magnitude at most √η/8. Squaring proves the assertion.
Thus every Y_m is bounded by its positive Koebe counterpart.

In (1) replace w by −w to remove the sign (−1)^k. Divide the new
coefficient on the right by Y_k for the inverse power and Y_{l−1}
for the direct power, omitting the scalar 2p. The result Z equals
μ plus an error of norm ≤1/8, by (2) and the ratio bounds, since
each lowering of a coefficient index costs at most a. Therefore
Re Z≥3/8, Z₀≥7/8, Z₀−Re Z≥7η/8 and |Im Z|≤√η/8.
In particular |Z|≤Z₀, which proves the Koebe comparison.

For μ<1/2, the same differential recursion without division gives
|Y_m|≤(3p/2)^m/m!. To see this substitute the inductive bounds
in mY_m=p Σ M_i^* Y_{m−i}. After division by p(3p/2)^(m−1)/(m−1)!
the right side has bound 1+1/8 by (2). The stated majorant is
below the corresponding Koebe coefficient because each Koebe ratio
is at least 3/2. Use these majorants in place of Y_k,Y_{l−1} when
normalizing (1). The absolute normalized coefficient is at most
1/2+1/8, whereas the Koebe normalization by the actual Koebe
coefficients gives at least 7/8. This completes the comparison.
The Koebe value is D(p,k,l) by polynomial interpolation. Finally
pass to limits of slit maps by coefficient continuity.

Run python3 -B research-campaign/goldman/lift_euler.py. This tests
the majorants and 612 exact finite Euler identities, including
nonunivalent formal inputs for the algebra. The analytic argument is
informal. No new Lean certification or unrestricted result is claimed.
