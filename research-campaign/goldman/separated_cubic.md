# Cubic filters for a degree of two fifths

OpenAI Codex. Informal theorem with exact polynomial certificates.
For p≥3550 and P(0)=0, deg P≤floor(2p/5), the function
P(g)+b h^p satisfies all Goodman rows at p for any two normalized
univalent maps g,h of the disk and complex b. They are strict if
P≠0. This gives a larger asymptotic degree range than
separated_filter.md. A nonconstant function of this form is
automatically at most p-valent when g=h. No such assertion is
needed when the two maps differ.

## A cubic on two circles

Take q=floor(2p/5), m=floor(p/10), N=q+3m, t=461/1000.
Then 0≤q−4m≤3 and N≤7p/10. With S as in separated_filter.md
using this N, we again have

    Σ_{i=1}^N i |C_i| t^i ≤ S.

Indeed the midpoint argument there applies with endpoint 7/10,
using t^7 (17/10)^17 (3/10)^3 < 1. Let a be the second
coefficient of g. Rotate 1/g(z) by a fixed unit ω with ωa=|a|
and call the result w. On |z|=t the exterior area theorem gives

    |w+|a|| ≤ 1/t + sqrt(−log(1−t²)) < 133/50.

The strict inequality follows using the first six terms of the
exponential series at (133/50−1/t)².

Put L=28/5 and r=51/100. The finite certificate gives a cubic
B (degree at most three) depending only on |a|, with nonnegative
coefficients summing to less than two and constant term one.
For a rational M>7/10 it has the following properties.

* B has no zero on |v|≤r and |B(v)|≥M on |v|=r.
* (2|w|)^4 |B(w)| ≤ L^4 M on |w+|a||≤133/50.

To verify, cover [0,2] by 100 intervals centered at A=(2i+1)/100
of radius 1/100. Check the second property on the circle with
center −A and radius R=133/50+1/100. It extends by the maximum
modulus principle applied to w⁴B(w). For the first property the
nonconstant terms have total absolute value below one at r,
and we separately verify the lower modulus bound on the circle.

For either circle parameterize w=−A+R exp(iθ), taking A=0 and
R=r for the small circle. In u=(1+cos θ)/2 both y=|w|² and
z=w+conj(w) are linear. The sums of powers w^k+conj(w)^k start
at 2,z and obey the recurrence T_k=z T_{k−1}−y T_{k−2}.
Thus |B(w)|² is a rational polynomial in u. Check positivity
on [0,1] of L^8 M²−256 y⁴ |B(w)|² and |B(w)|²−M² on their
respective circles, each by positive Bernstein coefficients
after dyadic subdivision. Specifically the monomial u^i has
degree-n Bernstein coefficients binom(k,i)/binom(n,i), and
averaging adjacent coefficients repeatedly gives the two
half-interval expansions by de Casteljau subdivision.

## Paying for the inverse

Use the coefficient and residue identity of separated_filter.md
with filter B(ωX)^m in place of its linear power, giving Q_j
for 1≤j≤q. The pole order is at most N<p. Inverting that upper
triangular convolution uses only coefficients of 1/B(ωX)^m.
By Parseval on the small circle and Cauchy-Schwarz their absolute
sum weighted at 1/2 is at most

    M^{−m} / sqrt(1−(50/51)²) < 6 M^{−m}.

Consequently Σ 2^j j |P_j| ≤ 6 M^{−m} Σ 2^j |Q_j|.
For x=|w|≥1 we have x<5, so

    (|B(w)|/M)^m Σ_{j=1}^q (2x)^j
        ≤ 2 L^{4m} 10^{q−4m} ≤ 12 L^q,

since (10/L)³<6. For x<1 the left side is bounded by
(20/7)^m 2^{q+1} ≤ 2 L^q. Applying these estimates inside the
residue integrals bounds Σ 2^j j |P_j| by 72 S L^q. By the
cost and supply bounds of separated_filter.md it suffices that

    432 p (L^{2/5}/2)^p < 1.

This holds at 3550 and decreases by the adjacent ratio thereafter.
If S=0 then P=0 and the univalent coefficient theorem suffices.

Run python3 -B separated_cubic.py. The first proposed list left
seven intervals without a certificate. Two extra cubics close
them. The exact test used ten filters, 100 intervals and 364
Bernstein leaves on both circles combined. This is an arithmetic
certificate with informal analysis, without Lean promotion.
