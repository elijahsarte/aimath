# Interpolating the signed density and missing-cut estimates

**Author: OpenAI Codex. Informal proof with exact rational checks.**
For each normalized univalent φ and polynomial P of degree at most p,
the n=p+1+h coefficient of P(φ) satisfies Goodman's bound whenever
h≥1 and p≥1536 h². The earlier singleton and pair results cover h=1,2.
Let h≥3 below, using the column notation and signed density proved in
growing_rows.md.

## Many jumps

When d≥256 h², take a good path to have m≥d/8 singletons. This gives
d≥2304 and x=h√d/(m−h+1)≤16/31, so the same insertion argument
retains half the h-singleton marked density on good paths.

Divide the internal cut positions into eight consecutive blocks by
floor(8i/d), omitting the first block. In block l≥1 there are at least
d/16−1 disjoint consecutive pairs. A pair succeeds with probability
at least (2l/(8+l))². Put

    A = ∏_{l=1}^7 (1 − (2l/(8+l))²/2).

The exact inequalities A>1/8 and A^11<2^−30 show that the probability
of a bad path is at most

    2^(d/8) A^(d/16−1) ≤ 8·2^(−d/22).

The large comparison therefore works if 512 d^(h+3)≤2^(d/22).
This follows by log₂d≤√d/4 for d≥2304 and
9/2304+(1/16+3/48)/4<1/22.

## Few missing cuts

Suppose d<256h², so j≥1280h² and d/j≤1/5. On a path with q
missing cuts there are at most q nonsingletons and at least d−2q
singletons. First suppose q≥1 satisfies

    q≤d/4,    q≤d²/(64h²).

The number m of singletons exceeds h. Write y=h/(m−h+1). Then
h≤d/(8√q), so y≤1/(3√q). When adding one more nonsingleton mark
to any marking, each insertion multiplier is at most (n−1)/j ≤ 6/5
by the individual insertion bound of growing_rows.md. Hence the sum
over such extensions is at most 2q. Relative to T_h, all terms other
than T_h together have absolute weight at most

    Σ_{a≥1} y^a Σ_{l=0}^{floor(a/2)} (2q)^l
    = 1/((1−y)(1−2q y²)) − 1 < 1,

because (1−1/3)(1−2/9)>1/2. The density here is positive.
The q=0 density is positive by the exact involution.

## Paying for all other paths

Only paths violating at least one displayed condition can contribute
negative mass A_q. A reordered path still has q missing cuts.
Consequently ρ, the ratio of products over starts, is at most
(1+d/j)^q by dividing the two products over missing cuts.
The final-jump involution, missing-cut weight estimate and
q!≥(q/e)^q give

    A_q/C ≤ [3(1+d/j) d²/(4jq)]^q,

where C is the all-singleton net mass. For q>d²/(64h²), the bracket
is at most 3·(6/5)·16/1280<1/20. For q>d/4 it is at most
3·(6/5)·(1/5)=18/25. In the latter case when q≤40, one also has
d≤160 and j≥1280·9, giving a bracket at most 1/20 again.
Therefore

    Σ (2+10q²) A_q/C ≤
      12 Σ_{q≥1} q² (1/20)^q + 12 Σ_{q≥41} q² (18/25)^q
      < 851/1000.

This suffices by the coupled comparison in growing_rows.md. No
general p-valent reduction is assumed. Run python3 -B
research-campaign/goldman/cut_interpolation.py for the exact numerical
inequalities. No Lean certification is claimed.
