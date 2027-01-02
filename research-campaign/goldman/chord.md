# Insertion density by a chord bound

OpenAI Codex. Informal theorem with exact scalar checks. For complex
polynomial lifts of degree at most p of normalized univalent maps,
the Goodman row at n=p+1+h holds for h≥1 and **p≥144h**.
High columns d=n−j≤p/18 separately hold for p≥432. Use the
notation and normalization of linear_rows.md and log_paths.md.

## Series ranges

The first two rows follow as before. Take h≥3, hence p≥432.
In log_paths.md retain the L bounds and replace the J tail cap
with (.212,.73,2.91) by evaluating the Euler correction at p=432.
Use x=1/18 for d≥23, 1/19 for 17≤d≤22 and 1/27 for 7≤d≤16.
Each tail scales down by at least the factor 18x. Both squared
and low-μ comparisons hold at the minimum exponent d−1 of each
range. For d≤6 use the earlier p/64 result.

Beyond these columns, take x=1/144. Using the old (.7,.125,1)
reciprocal bound and the universal L kernels gives nonlinear cap
(.032,.054,.166). The small-μ envelope at μ<.8 remains 1.65.
Otherwise the direct ratios have real part at least 1.568,
real deficit at least 1.834η and reciprocal cap (.64,.023,.70).
The step cap for B from signed_tail.md becomes (1.38,.13,1.57).
In particular its total is below 3.1. Each normalized ratio has
squared modulus at most 1−1.6η. In retained_deficit.md notation
T≥3η by concavity on [0,.2], and T≥4.8ηU by reciprocal Bernoulli.

## Density lower bound

For t=s+r and m≥ft singleton jumps, the insertion density from
linear_rows.md and lift_variations.md is at least

    ∏_{i=0}^{r−1} (m−i)/(t−i) ≥ ∏_{i=0}^{r−1} (f−(1−f)i/s).

When s≥ah and r≤h, pair opposite indices in the product. Their
product is at least f(f−(1−f)/a), by fixing their sum and taking
the extremes, and the central unpaired factor satisfies the same
bound after squaring. Thus density is at least λ^(−r) provided
λ² f(f−(1−f)/a)≥1. For r=1 use the sharper f directly.

Use consecutive upper bounds d≤p/c (last unrestricted).

    c   a   w    f    λ
    16  7   20   1/2  2.17
    13  8   16   1/2  2.14
    10  10  12   1/2  2.11
     8  13  10   1/2  2.1
     4  17   7   3/10 3.6
     2  35   4   1/6  6.5
     1  71   -   1/8  8.5

We permit exceptional probability up to 1/(16t³), costing .25η.
For c≥8 and 3a+1≤t<150, the number of missing cuts must reach
k=floor((1−f)t/2)+1. Its expected kth binomial moment is bounded
by binom(t,k)/(4c−2)^k by independence, Maclaurin's inequality
and the mean bound in retained_deficit.md. For larger t and also
c=4,2 use the respective Markov weights w from the table.
At c=1 parity_paths.md gives 16·2^(−7t/40).

## Weighted signed loss

Put b=1/f. Apply Young to the mixed term in E₁ with cost
.02δ₁+.423η. Then

    E₁ ≤ T+U(1.02[b(1−μ|α_s|²)+.25η]+(1.57+.423)η)
        ≤ 1.02bD,

since 4.8(1.02b−1)≥1.02(b+.25)+1.57+.423 for b≥2.
For r=2,3 let k=1.1λ^r. The cap for the real error of B_r is
at most 1.6r·1.5^(r−1) by direct multiplication. Use the Young
estimate from retained_deficit.md and 1−μ^r≤rη. This yields

    E_r ≤ T+k(D−T)+Uη(kr+.275+1.6r·1.5^(r−1)+.085·4^r).

Use T≥4ηU in the negative term and Uη≤D/3 in the remaining
positive part. At r≥4 use the earlier coarse estimate with .25
exception cost, giving 1.275+.55rλ^r+(3.1^r+.085·4^r)/3
for E_r/D. The signed_tail.md comparison at τ=2.007/((2−1/c)a)
now gives negative fraction below .95 throughout. The small-μ
comparison also holds in all seven ranges.

Run python3 -B chord.py. All bounds in the script use rational
arithmetic, with decimal displays only. No new Lean proof or
unrestricted p-valent conclusion.
