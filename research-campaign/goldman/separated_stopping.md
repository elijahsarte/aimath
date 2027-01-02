# A stopped walk for the Goodman cost

OpenAI Codex. Informal theorem. For normalized univalent disk
maps g,h, arbitrary complex b, P(0)=0 and deg P≤floor(.49p),
all Goodman rows hold for P(g)+b h^p from p≥32600, strictly
when P is nonzero. The former threshold was 54000. No valence
assumption on the sum is needed. Keep all filter and contour
choices of separated_fortynine.md.

## The prices are disjoint events

Set u=.69, W=u(1+u), β=(1+u)/u, a=1/β. For n=p or p+1 put

    v(n,j)=binom(n+j,n−j) a^(n−j) (1−a)^(2j).

These are the probabilities that a walk starting at zero with
independent steps 2 and 1 of probabilities a and 1−a reaches
2n at time n+j. Positive steps make these events disjoint.
Thus their sum from j=0 to n is at most one.

Each probability is at most sqrt(π/(8na(1−a))). Indeed bound
the Fourier coefficient of (1−a+a exp(it))^(n+j) by integrating
the modulus over [−π,π] with measure dt/(2π). The squared base
modulus is 1−4a(1−a)sin²(t/2). Use sin(|t|/2)≥|t|/π and extend
the resulting Gaussian integral to the line. Therefore

    ‖v(n,·)‖₂ ≤ 1.14 n^(−1/4).

Since H(j,n)=2j βⁿ Wʲ v(n,j)/(n+j), the combined cost of
separated_filter.md is at most

    2 βᵖ (1+β/(2p)) 1.14 p^(−5/4) ‖(Wʲ j Pⱼ)‖₂.

## Invert in squared norm

The upper triangular inverse on the weighted coefficients is
a polynomial in the backwards shift with coefficients of
1/B(ωX/W)^m, where B is the quartic, m=floor(q/4) and
q=floor(.49p). More precisely only the first q coefficients
of the power series act. Reverse the finite vector, multiply
its generating polynomial by this series and truncate.
Parseval bounds this operator by M^(−m), since 1/W<r and
the maximum principle gives |1/B|≤1/M throughout |v|≤r.
This avoids summing the absolute inverse coefficients.

For a single input i on its assigned contour, x=|ω/g|.
For x≥1 the Euclidean norm of ((Wx)^j) from j=1 to q
is at most 2(Wx)^q. Multiplying by (|B(w)|/M)^m gives at most

    2 (WL)^q ((R+2)/L)^(q−4m) ≤ 10.4 (WL)^q.

At x<1 the bound is 2 W^q 4^m≤2(WL)^q by the absolute
coefficient sum and M>1/2. Integrate by the triangle inequality
for vectors. Thus each input contributes at most
10.4 i |Cᵢ| t^i (WL)^q to the weighted norm.

## Threshold

The central binomial estimate in separated_poly.md gives
supply(p)≥.99·4^p/p^(5/2) since p(2p+1)/(2(p+1)²)>.99.
Using the same sixteen endpoint comparisons and normalized
input prices as before it suffices that

    24 p^(5/4) (.9995)^p < 1.

Its fourth power is rational and the adjacent ratio decreases
below one from p=32600. The strict comparison when P is
nonzero and the case P=0 now follow as in separated_filter.md.

Run python3 -B separated_stopping.py. The exact replay checks
80 hitting identities, all new constants and the rational
threshold, then repeats the prior endpoint and filter checks
on 107 cells with 2632 Bernstein leaves. No Lean promotion.
