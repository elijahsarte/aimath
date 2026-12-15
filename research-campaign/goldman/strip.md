# An open complex family of bivalent sextics

**Informal analytic proof with exact rational certificates.** In the setting
of line.md write S = Σaᵢ, after rotating the variable so this sum is real
and nonnegative. If S = 0 choose any rotation. The third and fourth
Goodman rows hold whenever every |Im aᵢ| ≤ 2/25. This extends the
line case to noncollinear data. No restriction on the phase of u is needed.

## Necessary conditions without a strip assumption

Let T = Σaᵢ², E = (S²−T)/2, t = |1−uS|, and r = |u|. Centering gives

    |E| ≤ 3S²/8 + Σ|aᵢ−S/4|²/2 ≤ 2+S²/4.

A fourth violation forces 12r+10t < |E| as in line.md. Since Sr+t ≥ 1,
the left side is at least min(10,12/S), with the second term omitted
at S=0. Thus S > 27/10. Also r < 3/8 since (12+10S)·3/8−10 exceeds
2+S²/4 at both endpoints 27/10 and 4 and the difference is concave.

A third violation forces |S−uE| > 5r+4t. For S ≤ 3/2 this contradicts
S ≤ S²r+St and S²+|E| ≤ 5. Otherwise substitute uS = 1−(1−uS) to get

    |S²+T| > 10Sr + (8S−2|E|)t ≥ min(10,8S−2|E|).

On [3/2,4] we have 8S−2|E| ≥ 8S−4−S²/2 ≥ S²+4 ≥ |S²+T|.
Consequently |S²+T| > 10 and S > √6. Moreover 4−|E|/S ≥ 5/2,
so t ≥ Sr−1 gives

    (5+5S/2)r < |S²+T|/(2S) + 5/2.

This forces r < 1/√6 < 41/100, by comparing the upper estimate
(S²+4)/(2S) + 5/2 with the left side for r = 1/√6. They agree at √6,
and the latter has strictly greater slope thereafter.

Put X = Σ(Re aᵢ)², Y = Σ(Im aᵢ)². Cauchy gives

    |S²+T|² ≤ (S²+X−Y)² + 4XY = (S²+X)²−Y(2S²−2X−Y).

As S² > 6 and X+Y ≤ 4, we need S²+X > 10. If the real parts are
nonnegative then X ≤ S, so S > 27/10. The last strict radius inequality
now gives (5+5S/2)r < (S+1)/2 + 5/2, hence r < 3/8.

## The strip estimate

Take R = 67/100, ε = 2/25 and

    L(x) = 123/200 − (103/100)(x−27/40).

The script strip.py verifies the uniform inequality

    √((1−x)²+ε²) < L(x)(1−R√(x²+ε²))     (0 ≤ x ≤ 1).

It uses 20,000 closed intervals, taking the numerator at the left
endpoint and both decreasing positive right-hand factors at the right
endpoint. The two square roots are rounded upwards by exact integer
arithmetic. This covers the entire interval.

Thus |1−aᵢ|/(1−R|aᵢ|) ≤ L(Re aᵢ) when Re aᵢ ≥ 0. If all four satisfy
this condition their product of ratios is at most L(S/4)⁴ by AM–GM.
But L(27/40)⁴ < R(R−3/8)/(1+3/8), contradicting the saturation test
of line.md at ζ = −1.

Otherwise S > √6 > K = 61/25 forces exactly one negative real part,
say −x with 0 < x < 3−K. Its ratio is at most
(251/250+x)/(1−R(x+ε)), since (251/250)² ≥ 1+ε². Thus the product
is at most

    (251/250+x)L((K+x)/3)³/(1−R(x+ε)).

This decreases because 1+R/(1−R(3−K+ε)) < (103/100)/L(K/3).
At zero it is below R(R−41/100)/(1+41/100), again impossible.

These deductions are conditional on the stated factorization and
bivalence. They exclude the entire complex strip for both rows. They
do not settle general sextics, arbitrary Taylor series or all p.
