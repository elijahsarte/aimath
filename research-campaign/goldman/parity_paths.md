# Alternating pairs of cuts in the lift comparison

OpenAI Codex. **Informal theorem.** For every normalized univalent
φ and complex polynomial P of degree at most p, the Goodman row for
P(φ) at n=p+1+h holds for h≥1 and p≥2560h.

Continue from linear_rows.md and lift_variations.md, whose notation
and coefficient representation are used here. The cases h=1,2
follow by singleton_paths.md and pair_paths.md in their stated
ranges. For h≥3 the high-column result covers d=n−j≤p/64.
Otherwise s=d−h>39h. Split the remainder into cases I (d≤p/16)
and II (d>p/16). In II, s>159h.

## Direct factors

Write x=1/2560 and a=1.825x. Only direct coefficients up to
q≤h≤xN occur in the signed comparison. For μ<.8 use the direct
envelope (1.65N)^q/q! since the nonlinear ratio tail
F(a)/a−4<.05. Thus |Y₀|≤.825, while |Y_r|≤1. For
τ=(2+x)/39 and T=τ/(1−τ), we have 2T<.175.

For μ≥.8 keep the ratio bounds from lift_variations.md.
In the direct ratio recursion the nonlinear error now has
each component ≤.05 by the preceding scalar tail test at a.
Thus Re x_q≥1.55, and its inverse has cap (.65,.023,.68)
using the same reciprocal formula. In the formula for R from
linear_rows.md, its nonconstant terms have total norm at most
M(a)−1<.004. Hence the normalized step ratio has cap

    (2+x) (.65,.023,.68) (1.004,.004,.004) < (1.31,.06,1.4).

Its norm is below three. Consequently B_r has norm ≤3^r
and imaginary component ≤.06r (1.31)^(r−1) ≤.12·2^(r−1)
by multiplication (check r=1,2 then consecutive ratios).

## Pair concentration

Let t=s+r, 1≤r≤h. The exceptional probabilities below are
taken in the size-t inverse path law. In I, a missing cut has
probability ≤t/(2j)≤1/30. If fewer than t/2 singletons occur,
the number of missing cuts exceeds t/4. Markov applied to
16 raised to this number bounds the probability by
(1.5/2)^t≤2^(−t/3).

In II, consider all pairs of consecutive cut positions, endpoints
0 and t included. Let m count successful pairs (both positions are
cuts), hence singletons. Divide pairs by parity of their start.
Within a parity the pairs are independent. Cauchy–Schwarz gives

    E 2^(−m) ≤ ∏_{i=0}^{t−1} (1−3 Pr(pair i succeeds)/4)^(1/2).

For floor(10i/t)=l the probability is at least (2l/(10+l))².
Each block has at least t/10−1 starts. Write A for the product of
the ten corresponding factors before taking square roots.
Since 1/128<A<1/64, the probability of m<t/5 is at most

    2^(t/5) A^((t/10−1)/2) ≤ 16·2^(−t/10).

In each case four times t³ times the probability is below 1/50,
by checking t=117 and t=477 respectively and then consecutive
ratios. The exceptional contribution to δ_r is thus at most η/50.

## Closing the square comparison

Outside the exceptional set the interleaved law dominates
λ^(−r) times the natural law with λ=2.2 or 5.2, since
(m−r+1)/t≥1/2−1/39 or 1/5−1/159 respectively.
Using η≤5D/9 gives

    δ_r/D ≤ λ^r (1+5r/9)+1/50 ≤ k^r,

where k=3.5 or 8.2. Check r=1,2 then the growth ratio is
at most 1.5λ<k.

We claim E_r≤c^r D for c=6 or 13 respectively. For r=1 the
ratio E₁/D is at most 1+k+1.4·5/9+.06√(2k·5/9)<c.
For r≥2 the squared-product bound of linear_rows.md and the
imaginary estimate above give

    E_r/D ≤ 1+2k^r+3^r+.01·4^r ≤ c^r,

by checking r=2 and comparing growth rates. Taking τ=(2+x)/39
or (2+x)/159 and T=τ/(1−τ) gives
2(1+2T)cτ/(1−cτ)<.99 in both cases. Thus the square
comparison succeeds as claimed.

Run python3 -B research-campaign/goldman/parity_paths.py for
exact rational checks. There is no new Lean certification.
