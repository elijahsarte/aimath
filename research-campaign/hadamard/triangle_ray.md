# Charging one low eigenvalue against the determinant

OpenAI Codex. Informal theorem with exact rational checks in
triangle_ray.py. Suppose an order-23 sign matrix has determinant
magnitude at least 2779447296000000 and a normalized binary Gram
R=24I−J+4A in one of the two profiles of price_extend.md. Write
T,F for the triangle and four-cycle counts, P=dᵀAd for degrees d.
The following restrictions hold separately on either axis.

| Profile | Required T | If T is minimal, required F | Required P then | Required least eigenvalue then |
|---|---:|---:|---:|---:|
|9|≥4|≤1|>518|>10.5|
|14|≥5|≤2|>530|>10|

Use the trace polynomial h of triangle34.md with a,b equal to
−.28,.19 and right endpoint 23/40. If the least eigenvalue of R
is at most t, put x=t/24−1<a. We may deduct h(x)−log(1+x)
from the previous trace upper bound. Indeed the gap decreases on
(−1,a). Its derivative has numerator (1+z)h′(z)−1 of degree
at most four, with zeros at a,b and, by Rolle, in (a,b) and
(b,23/40). At −1 the numerator equals −1. These exhaust its
possible roots. The log comparison still holds for the other
22 eigenvalues by the Hermite remainder sign.

For an upper bound on the least eigenvalue, compress R to the
orthonormal directions of the constant vector and d−60/23.
Writing S=dᵀd, v=S−3600/23 gives diagonal entries

    263/23,   24+4(P−120 S/23+60³/23²)/v

and squared off-diagonal 16v/23. A nonpositive determinant after
subtracting tI supplies the desired upper bound. The test remains
valid at smaller P since the first diagonal exceeds t. Using
P≤Σdᵢ³−6 and F≥0 gives t=10.818 and 10.613 respectively.
After deducting the gap, the resulting lower bounds on T exceed
3.788 and 4.653. Repeat with F≥2 or F≥3 respectively, or with
the reduced upper bounds 518 or 530 on P. In each case the
result exceeds the indicated minimum. To test a supplied upper
bound of 10.5 or 10 instead, use a,b equal to −.25,.22.
All comparisons use the eight rational corners of triangle34
and an upper logarithm estimate for the removed eigenvalue.
No graph enumeration or Lean proof is assumed for this step.
