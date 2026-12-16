# The path law for the logarithm

OpenAI Codex. Informal theorem for normalized univalent φ and complex
polynomials P of degree at most p. The Goodman row for P(φ) at
n=p+1+h holds for every h≥1 with **p≥288h**. Independently the
high columns d=n−j≤p/18 hold for p≥864. This uses lift_euler.md,
lift_variations.md, compensated_kernel.md and signed_tail.md.

## Infinitesimal powers

Start with the reversed flow paths of lift_euler.md for [z^m] H^j,
m≥1. The identity for positive integral j extends polynomially since
each side has degree at most m in j. Differentiate at zero and multiply
by m. This gives L_m with the very same path phases and signs but
the absolute weights telescope. For cuts 0=r₀<⋯<r_s=m the weight is

    m ∂_j ∏_{i=1}^s (2(j+r_{i−1})/r_i) |_{j=0} = 2^s.

Total weight is 2·3^(m−1), with independent internal cuts of probability
2/3. The expected sum of squared jump lengths is
m+2 Σ_{r=1}^{m−1}(m−r)/3^r ≤2m by counting pairs in the same block.
Thus singleton_paths.md (2), in either time order, gives expected
squared phase error ≤4m²η. Taking half for the real loss and the
square root for the imaginary bound gives component cap
2·3^(m−1)(1,2m,2m²) even when summing with signs.

Use this from m=3 onward. For μ≥.86 take L₂=4μ²−2ν from the
quadratic formula of lift_euler.md. Its real difference from 2 is
−4(1+μ)η+2(1−Re ν), between −8η and 8.56η. Since ∫ Im f=0,

    |Im L₂| = 4 |∫ (2x Re f−1) Im f| ≤ 4√(2η(1/3+4η)).

Indeed (2x Re f−1)² ≤ (2x−1)²+4(1−Re f).
Consequently a cap for L₂ is (3.8,5.4,8.6).

## Euler comparison

Take x=1/18 and U=(.65,.17,1.2). The higher terms of L divided
by its variable and the nonconstant terms of J at Ux have caps

    (.164,.410,1.34), (.207,.701,2.79).

The exact calculation in log_paths.py uses the preceding L and the
old A, p≥768 and exponents through 179. The new cap sums from m=3
are ≤8^m by the first value and successive ratios. Thus the previous
scalar majorants still control the remaining sums. Use R=1/22 and
ε=181²(.65x/R)^180 as in compensated_kernel.md.

For μ≥.86 the real ratio is at least y=1.556 and real deficit
is between .66η and 3.34η. The inverse test therefore closes at U.
The squared power savings per step and squared kernel excess, in
units of η relative to the reference squares, are respectively
at least c and at most C with

    c=(.66(y+2−x)−.410²)/(2+x)²,
    C=(1.79·2.414+.701²)/.793².

As 23c>C this proves the claim for d−1≥23. For μ<.86 use
the factorial envelope 1.9 with a=x/1.9. The ratio is bounded
by 1.72+5a+18a²/(1−3a)<1.9 using |L₂|≤5. In J the increase
from replacing 3.8 by 5 costs at most 1.2a B(a). Hence
(1.9/(2−x))^23(.86+.207+1.2a B(a))<.793 suffices.

When d≤p/64 use the old theorem. Otherwise d≥14 since p≥864.
For d≤23 we can halve x, hence halve each higher cap. The same
proof applies with y=1.638, .66 replaced by 1.33, .410 by .205,
1.79 by .395, 2.414 by 2.207 and .793 by .8965. Both squared
and factorial comparisons now succeed with exponent 12.

## Signed comparison

As before use the first two rows separately. For h≥3 we have
p≥864 and may assume d>p/18. At direct radius x=1/288 the old
reciprocal cap (.7,.125,1) gives nonlinear cap (.016,.025,.073)
and M(1.825x)<1.027. For μ≥.8 the real ratio is at least 1.58,
its reciprocal has cap (.64,.013,.66), and the normalized step
cap remains (1.38,.13,1.5). For μ<.8 use envelope 1.65 since
1/1.65<.7 and the nonlinear absolute bound .016 used the universal
L₂ cap of lift_variations.md. Thus |Y₀|≤.825³.

Use consecutive ranges indexed by the upper bound p/c on d
(the final range covers all remaining d). The other columns are
the s/h lower bound, minimum t, reciprocal upper bound on average
missing probability, Markov weight, singleton fraction, λ,b,M.

    c    s/h    t   mean⁻¹  w    frac    λ    b    M
    16    15    45     60   16    1/2   2.5   5   6.25
    11    17    51     40   13    1/2   2.5   5   6.25
     8    25    75     28    8    1/2   2.5   5   6.25
     4    35   105     12    6    1/3   3.3   6   8
     2    71   213      6    3    1/4   4.4   8  13
     1   143   429      -    -    1/5   5.3   8  13

For the fifth row use average ≤t/(4j+2t)≤1/6 from the same
missing-cut formula. The Markov threshold is half the complement
of the singleton fraction. In the last row use parity_paths.md
at 429. All exceptional losses stay below .02η. Apply signed_tail.md
with numerator 2.004 in τ. The largest negative fraction is below
.958. This finishes the comparison.

Run python3 -B research-campaign/goldman/log_paths.py for the exact
rational estimates. No new Lean result or unrestricted claim.
