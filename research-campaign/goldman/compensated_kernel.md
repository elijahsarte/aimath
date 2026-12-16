# Using the power slack to compensate the kernel

OpenAI Codex. Informal extension of signed_tail.md. For every
normalized univalent φ and complex polynomial P of degree at
most p, **p≥512h** suffices for the row n=p+1+h, h≥1.
The independent high-column range is now d=n−j≤p/32 for p≥1536.

## Kernel

Use lift_euler.md and the component arithmetic of lift_variations.md.
For d≤p/64 the existing lemma suffices. Thus d−1≥23 since p≥1536.
Take x=1/32 and U=(.66,.18,1.21). Majorizing L and J as before,
the sums of the higher terms (exponents ≥1 in both series after
dividing L by its series variable), weighted by Ux, are bounded by

    (.162,.396,1.53) and (.212,.685,2.92).

The exact computation through exponent 39 uses lift_variations.py.
For higher exponents k the sum of the components of U^k is bounded by
(k+1)² .66^k as seen by expanding the product (the linear coefficient
relative to .66^k is bounded by 2.5k and the quadratic by k(k−1)/2).
Thus in the previous geometric tail test at R=1/24 take
ε=41²(.66x/R)^40. The polynomial of degree up to four times the
geometric factor is decreasing from exponent 40 onwards.

When μ<.86 use the factorial envelopes with factor 1.89.
The absolute nonlinear contribution to the recurrence is at
most .162 since 1/1.89<.66. The envelopes relative to their
Koebe coefficients cost at most (1.89/(2−x))^(d−1), with
d−1=k+l−1 the combined exponent of the two powers in the kernel.
This factor times .86+.212 is less than 1−.212.

For μ≥.86 the ratio induction now has Re x_m≥1.558 and real
deficit between .47η and 3.53η. Inverting gives cap U, using
the same reciprocal test as before. Relative to the squared
Koebe modulus each adjacent ratio costs at most 1−cη where

    c=(.47(1.558+2−x)−.396²)/(2+x)².

Indeed use the difference of squares for the real parts and
subtract the maximum imaginary square. In the normalized kernel
we only have Re Z≤Z₀+1.92η and |Im Z|≤.685√η. However
both real parts are positive and sum to at most 2.424.
The kernel therefore costs at most 1+Cη in squared modulus
relative to Koebe, with

    C=(1.92·2.424+.685²)/.788².

Since 23c>C, Bernoulli's inequality on (1−cη)^(−23)
absorbs the whole kernel loss. This completes the Euler test.

## Remaining columns

As before, the first two h are covered separately. For h≥3 the
new high-column range applies since p≥1536. For d>p/32 follow
signed_tail.md. With the **direct** x=1/512, put a=1.825x.
The scalar F(a)/a−4<.28 gives a direct envelope of 1.88
for μ<.8, hence |Y₀|≤.94³. For μ≥.8 use the reciprocal cap
(.7,.125,1) from the old p/64 test. Through the smaller direct
range, the nonlinear ratio contribution has cap (.01,.014,.04)
by exact convolution and the old geometric tail, so Re x_q≥1.59.
Since the direct reference is at least 2, the inverse cap improves
to (.64,.01,.66). The old step cap (1.38,.13,1.5) still holds.

Use four ranges d≤p/16, p/16<d≤p/8, p/8<d≤p/4 and d>p/4.
Their lower bounds on s/h are 15,31,63,127. For the first three,
use the missing-cut Markov argument with triples
(minimum t, reciprocal mean bound, weight)

    (45,60,16), (93,28,8), (189,12,4).

Each gives the same exceptional loss ≤.02η. The final range
uses the unchanged parity argument for t≥381. The first three
ranges all use λ=2.5, b=5 and M=6.25, the last λ=5.3,b=8,M=13.
In τ replace 2.001 by 2.002 and take the denominating parameters
16,8,4,1. The exact signed comparison has negative fraction below
.96 in every case and .94³+2τ/(1−τ)<1.

Run python3 -B research-campaign/goldman/compensated_kernel.py.
The proof uses the prior analytic lemmas and exact rational scalar
checks. It is outside Lean and does not settle unrestricted valence.
