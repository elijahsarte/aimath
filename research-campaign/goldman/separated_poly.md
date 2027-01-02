# Arbitrary lower polynomials below a computed degree

OpenAI Codex. Informal theorem using the classical univalent
and inverse coefficient bounds of [inverse_deficit.md](inverse_deficit.md)
and [separated_powers.md](separated_powers.md). Let g,h be arbitrary
normalized univalent maps of the disk, b complex and P a polynomial
with P(0)=0, deg P≤q<p. Then

    f=P(g)+b h^p

satisfies all Goodman inequalities at p if

    Σ_{j=1}^q cost(p,j) < supply(p),

    cost(p,j) = binom(2j,j)/j · (H(j,p)+H(j,p+1)/(2p)),
    supply(p) = (2p+1) binom(2p,p)/(p(p+1)²),

where H(j,n)=binom(n+j−1,n−j). All rows are strict when P≠0.
For h=g this covers compositions with valence at most p unless
constant. For independent maps the theorem makes no valence claim.
At p=100,500,1000 the test covers q up to 32,165,331 respectively.

## Inverting the lower terms

Let u denote the local inverse of g and Cᵢ the coefficients of f.
The inverse coefficient theorem bounds u coefficientwise in modulus
by U=X(1+U)² with U(0)=0. For j≤q the coefficient of P is
[Xʲ]Σ_{i=1}^j Cᵢ u(X)ⁱ since h^p has order p. By Lagrange inversion,

    |[Xʲ]P| ≤ Σ_{i=1}^j |Cᵢ| (i/j) binom(2j,j−i)
             ≤ binom(2j,j)/j · S,
    S = Σ_{i=1}^q i |Cᵢ| binom(2p,p−i)/binom(2p,p).

Indeed the normalized shifted binomial ratio is the product
of (j−l+1)/(j+l) for l=1,…,i and increases with j. Express b
using the degree p coefficient and use the monotonicity in
separated_powers.md. For n>p we obtain

    |Cₙ|/H(p,n) ≤ |C_p| + S Σ_{j=1}^q cost(p,j).

For each i≤q the Goodman weight D(p,i,n) divided by H(p,n)
is at least its value at n=p+1, namely

    (i/p) binom(2p,p−i) (2p+1)/((p+1)²−i²).

These columns therefore pay at least S times supply(p). The
degree p column pays |C_p|. If P is nonzero so is S.

## An elementary sufficient degree range

It suffices that 1≤q≤p/3 and (3q+1)4^{p−3q}≥16p².
These imply p≥5. Set

    Lⱼ = 2 binom(2j,j) binom(p+j,p−j)/(p+j).

The cost equals Lⱼ times 1+(p+j)/(2p(p+1−j))≤1+1/p.
For 2≤j≤q the ratio L_{j−1}/Lⱼ is j²/((p+j−1)(p−j+1))≤1/8.
Use the central binomial bounds

    4^p/(2√p) ≤ binom(2p,p),    binom(2q,q) ≤ 4^q/√(3q+1),
    binom(a,floor(a/2)) ≤ 2^a/√(a+1).

The first two follow by induction. The last follows from the
second for even a and the identity binom(2r−1,r−1)=binom(2r,r)/2
for odd a. Thus the sum of costs divided by supply is at most

    (16/7)(1+1/p)³ p 2^{3q−p}/√(3q+1) < 1,

using (16/7)(6/5)³<4. This reaches q=p/3−O(log p).

Run python3 -B separated_poly.py. Exact arithmetic checks 57155
inverse column comparisons and 14360 degree cases, and computes
eleven cutoffs. The analytic proof and coverage are informal.
