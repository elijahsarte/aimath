# Quartic filters at slope 12/25

OpenAI Codex. Informal theorem with exact arithmetic checks.
For normalized univalent g,h on the disk, complex b, P(0)=0,
p≥24000 and deg P≤floor(12p/25), every Goodman row holds for
P(g)+b h^p. If P is nonzero each is strict. The estimate
requires no valence assumption. In particular when g=h
the nonconstant compositions have valence at most p.

## Costs and contour choices

Take q=floor(.48p), m=floor(q/4), N=q+4m≤.96p. Use the
tilted estimate of separated_weight.md with u=.73, W=u(1+u),
β=(1+u)/u. Each cost H(j,p)+H(j,p+1)/(2p) is bounded by
(3j/p) β^p W^j. Take r=.793 for the inverse series, so rW>1
and the Parseval factor 1/sqrt(1−(rW)^(−2)) is below 20.

For a the second coefficient of g, rotate 1/g by a unit
ω with ωa=|a| to obtain w. For input i choose t as follows.
On |z|=t we have |w+|a||≤R by separated_radial.md, using
2/t for the first contour, the second-point estimate at .74
and the exterior area estimate for the remaining contours.

| i/p | t | R | L |
|---|---:|---:|---:|
| [0,.085] | .9999 | 2.0003 | 2.3163 |
| [.085,.16] | .74 | 2.189 | 2.4431 |
| [.16,.31] | .56 | 2.4 | 2.7040 |
| [.31,.56] | .38 | 3.027 | 3.5837 |
| [.56,.76] | .22 | 4.769 | 6.6403 |
| [.76,.886] | .105 | 9.63 | 20.8641 |
| [.886,.96] | .04 | 25.041 | 123.12 |

## The common quartic

For each of 100 cells of width .02 in 0≤|a|≤2 choose one
real quartic B with B(0)=1. The certificate verifies the
sum of absolute coefficients is below two, so B has no
zeros on |v|≤1. Several proposed fourth coefficients are
negative. The absolute sum test allows those signs.

Set M=B(−r)−.00001>1/2. The following simultaneous tests use
Bernstein positivity on the inverse circle and seven outer
circle boundaries. On each outer disk replace |a| by its cell
midpoint and increase R by .01. The maximum principle then
gives the indicated estimate throughout the required disk.

    |B(v)|≥M on |v|=r,
    |w|⁴ |B(w)|≤L⁴ M on |w+|a||≤R.

The numerical search normalized B(−r)=1 before rescaling to
constant coefficient one, minimizing a smooth approximation
to the maximum weighted modulus on angular samples. Only
the exact checks using the rounded coefficients enter the proof.

## Inversion and endpoint test

The triangular convolution in separated_filter.md with filter
B(ωX)^m uses input only through N<p. As in separated_contours.md
evaluate the summand for input i on its own contour. At
x=|w|≥1 the geometric sum obeys

    (|B(w)|/M)^m Σ_{j=1}^q (Wx)^j
        ≤ 5 (WL)^q ((R+2)/L)^(q−4m) ≤ 40 (WL)^q,

since W/(W−1)<5, q−4m≤3 and R+2<2L. For x<1 use
5 W^q 4^m ≤ 5 (WL)^q. Including the Parseval factor, the
bound per input for Σ W^j j |P_j| is 800 i |C_i| t^i (WL)^q
where C_i is the input coefficient of the full function.

By the price and supply estimates of separated_contours.md
it suffices, for s=i/p and I(s)=(1+s)log(1+s)+(1−s)log(1−s),
to have

    4800 p^(3/2) ((β/4) (WL)^.48 t^s exp(I(s)))^p < 1.

The parenthesis is below .999 by exact comparison of its
thousandth power at both endpoints of each interval and
convexity of its logarithm. The inequality with this base
holds at p=24000 and decreases thereafter by its adjacent
ratio. This pays strictly for any nonzero input. Zero weighted
input implies P=0 and the univalent coefficient bound applies.

Run python3 -B separated_quartic.py. All fourteen endpoints and
100 cells passed. The outer Bernstein leaf counts were 222, 235,
169, 144, 111, 114, 100 and the inverse circle used 100.
This verifies the arithmetic only. No Lean promotion.
