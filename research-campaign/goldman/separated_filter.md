# Using the zero intermediate inverse coefficients

OpenAI Codex. Informal theorem. In separated_poly.md the composition
P(g)+b h^p with arbitrary b and P(0)=0 satisfies all Goodman rows, strictly if P is
nonzero, whenever p≥896 and deg P≤floor(3p/8). The two normalized
univalent maps need not coincide. Only for h=g do we automatically
have valence at most p for nonconstant compositions. This raises the
previous asymptotic sufficient slope from 1/3 to 3/8.

## Filter before taking absolute values

Put m=floor(3p/16), q=floor(3p/8), N=q+m, t=11/20. Write C_i
for the Taylor coefficients of the full function. Set

    S = Σ_{i=1}^N i |C_i| binom(2p,p−i)/binom(2p,p).

Then Σ_{i≤N} i |C_i| t^i ≤ S. Indeed the binomial ratio is a
product of (p−l+1)/(p+l) from l=1 to i. Its log is at least
the integral of log((p−x)/(p+x)) from 0 to i by concavity.
Indeed each midpoint value dominates the corresponding integral
on one unit interval. Adding 1/2 to numerator and denominator
increases that midpoint ratio because it is below one.
The integral divided by i decreases with i. At i/p=9/16 the
required comparison reduces to

    (11/20)^9 (25/16)^25 (7/16)^7 ≤ 1.

Let a be the second coefficient of g, |a|≤2. For w=1/g(z) on
|z|=t the exterior area theorem applied to 1/g(1/Z) gives

    |w+a| ≤ 1/t + sqrt(−log(1−t²)) ≤ 61/25.

Indeed the negative-power coefficients b_j satisfy Σ j|b_j|²≤1,
so use Cauchy-Schwarz. The numerical bound follows already from
exp( (61/25−1/t)² ) > 1/(1−t²) using three Taylor terms.

Put B(w)=(1+conj(a) w/10)^m. For 1≤j≤q define

    Q_j = Σ_{l=0}^m [w^l]B(w) (j+l) P_{j+l}
        = (1/(2πi)) ∮ w^j B(w) Σ_{i=1}^N i C_i z^{i−1} dz,

integrating on |z|=t. Indeed N<p so we may replace the truncated
derivative by the derivative of P(g), since each pole has order at
most N. Use the change of variable g(z) in the residue. Crucially,
P_{q+1} through P_N vanish, while C_{q+1} through C_N are available.
Invert this upper triangular convolution using the series 1/B.
Since |a|≤2, the absolute coefficient sum of 1/B at 1/2 is at
most (10/9)^m. Thus

    Σ_{j=1}^q 2^j j |P_j| ≤ (10/9)^m Σ_{j=1}^q 2^j |Q_j|.

## The joint bound

Put x=|w|, y=x² and A=|a|². Expanding the filter gives

    |1+conj(a)w/10|² ≤ 1+(61/25)²/10−y/10+A(y−10)/100.

For y≤10 use A≥0 and for y≥10 use A≤4. In the first interval
y²(8/5−y/10) is increasing. In the second use y²(6/5−3y/50),
whose maximum occurs at y=40/3. Consequently

    max(1,2x)^4 |1+conj(a)w/10|² (10/9)² ≤ 1405.

Here x<5 by the disk bound. Since q≤2m+1, when x≥1 we have
Σ_{j=1}^q (2x)^j ≤ 2 (2x)^q ≤ 20 (2x)^{2m}. For x<1
the sum is at most 2^{2m+2}, and the squared filter factor
including (10/9)² per copy is below 2. Thus in either case
the integral and convolution bounds give

    Σ 2^j j |P_j| ≤ 20 S 1405^{m/2}.

By separated_powers.md it suffices that Σ |P_j| times
H(j,p)+H(j,p+1)/(2p) be less than S times supply(p) when S>0.
Use the central binomial estimates of separated_poly.md. We have

    H(j,p) = 2j binom(p+j,p−j)/(p+j) ≤ 2j 2^{p+j}/p^{3/2}.

Applying this also at p+1 gives a bound of 3j 2^{p+j}/p^{3/2}
for the H sum. Moreover supply(p)≥4^p/(2p^{5/2}) because
p(2p+1)≥(p+1)² for p≥2. Hence it suffices that

    120 p (1405^{3/32}/2)^p < 1.

This holds at 896 and the left side decreases thereafter by the
adjacent ratio. The coarser preliminary test with 20p^4 failed
even at 2048. If S=0 then P=0, and the univalent coefficient bound
for h suffices. The proof is informal and uses classical univalent
function results. The new estimate exploits cancellations in the
inverse coefficients without restricting the phases of P.

Run python3 -B separated_filter.py. Exact arithmetic checks the
rational constants, 11125 binomial columns, 7450 cost bounds and
7447 convolution identities. These tests do not certify the
analytic theorems in Lean.
