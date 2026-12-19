# Tilting the cost of the low coefficients

OpenAI Codex. Informal theorem with exact polynomial checks. Take
P(0)=0, normalized univalent g,h in the disk and arbitrary complex b.
Then P(g)+b h^p satisfies every Goodman row, strictly if P is
nonzero, for either of these ranges.

| Degree bound αp | First p | t | R | L |
|---|---:|---:|---:|---:|
| 2p/5 | 1600 | .461 | 2.66 | 2.83 |
| 81p/200 | 16000 | .456 | 2.677 | 2.848 |

The first line lowers the threshold of separated_cubic.md. The
second increases its degree range. As before, the nonconstant
examples with g=h have valence at most p. No valence assertion
is needed for distinct maps.

## A noncentral binomial estimate

Let q=floor(αp), m=floor(q/4), N=q+3m, u=17/20, W=u(1+u)
and β=(1+u)/u. In the expansion of (1+u)^{p+j} retain just
the term of degree p−j. Thus

    H(j,p) = (2j/(p+j)) binom(p+j,p−j) ≤ (2j/p) β^p W^j.

Applying the same estimate at p+1 and using β≤p gives

    H(j,p)+H(j,p+1)/(2p) ≤ (3j/p) β^p W^j.

Reducing the weight from two to W requires controlling the inverse
filter on a larger circle. Set r=16/25, so rW=1.0064. Use the
same cubics as separated_cubic.md with the following new bounds
for each second-coefficient cell.

* With w the rotated reciprocal of g, the price inequality for
  the first N coefficients with weight t holds by the midpoint
  argument at s=7α/4 and t^s (1+s)^{1+s} (1−s)^{1−s}<1.
  On the circle |z|=t the area estimate gives |w+|a||<R.
* The cubic B has constant term one, nonnegative coefficients
  summing to less than two and no zeros in the closed disk
  of radius r. Its modulus on the boundary is at least M>7/10.
  On the reciprocal disk |w+|a||≤R we have |w|⁴ |B(w)|≤L⁴ M.
  These inequalities use the same two-circle Bernstein checks,
  with the outer upper bound now squared as L⁸ M².

## Inversion and final cost

By Parseval as before, the coefficient sum of the reciprocal
of the rotated filter power, weighted at 1/W, is at most

    M^{−m}/sqrt(1−(rW)^{−2}) < 10 M^{−m}.

In the residue integral at x=|w|≥1 the geometric sum satisfies

    (|B(w)|/M)^m Σ_{j=1}^q (Wx)^j
        ≤ 3 (WL)^q (5/L)^{q−4m} ≤ 18 (WL)^q.

Indeed W/(W−1)<3, x<5, q−4m≤3 and (5/L)³<6. For x<1
the same left side is at most 3 W^q (20/7)^m ≤ 3 (WL)^q.
Consequently the convolution argument in separated_filter.md
bounds Σ W^j j |P_j| by 180 S (WL)^q using its first N prices.
Here S is the weighted sum of i |C_i|, with normalized binomial
weights, for the full function's coefficients through index N.

Using supply(p)≥4^p/(2p^{5/2}) as before, it suffices that

    1080 p^{3/2} (β (WL)^α /4)^p < 1.

For each range the exact test squares this inequality at the
indicated starting point and checks that the adjacent ratio
is less than one there. The ratio decreases thereafter. If
S vanishes use P=0 and the univalent coefficient theorem.

Run python3 -B separated_weight.py. Both sets of 100 cells
used ten cubics. The respective counts of Bernstein leaves were
386 and 378. A trial at α=.41 with the same weights and filter
list left uncovered intervals. This is an informal analytic
argument with exact arithmetic checks, without Lean promotion.
