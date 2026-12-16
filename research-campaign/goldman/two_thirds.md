# Shorter logarithmic averaging triples the coefficient neighborhood

**Informal theorem, with exact scalar checks.** Let f be analytic and at
most p-valent on the open unit disk, p≥2, with first term bₚ zᵖ. If
|bₚ₊₁|≤3p|bₚ|/100, every Goodman inequality at n>p holds strictly.
Notation and the analytic area estimates are those in near_gap.md,
tail.md and double_tail.md. Normalize bₚ=1. Here δ=3/100.

## A more concentrated average

Write r=s³, y=−log s and average the logarithmic energy inequality
at radii s^{2x} for x uniform on [0,1]. As in tail.md first truncate
to [ε,1] with ε<1/2, then pass to the limit. The ratio mₙ²/m₂ₙ is
bounded by 2/(ny), and r^{2n}/m₂ₙ is bounded by
4ny exp(−4ny)/(1−exp(−4ny)) using the moment formula for the
truncated uniform measure. These bounds justify the same dominated
limit. The limiting moments are mₙ=(1−s^{2n})/(2ny).
Put q=sⁿ. The three sums over n≥2 in the weighted square completion
of double_tail.md become

    X=Σ 2y q⁶/(1−q⁴),
    Y=Σ 2q³/[n(1+q²)],
    Z=Σ (1−q²)/[2yn²(1+q²)].

The ratio of the nth terms of X and Z equals
(2ny q³/(1−q²))²≤1 by exp(2ny)≥1+2ny. Therefore β=√(X/Z)≤1
and the separate n=1 contribution is bounded by 2δ, giving

    U(r) ≤ Y+2√(XZ)+2δ ≤ X+Y+Z+2δ.

For the second bound subtract the log singularity explicitly. With
q=exp(−x), define

    J(x)=2q⁶/(1−q⁴)−2q⁵/[x(1+q²)]+(1−q²)/[2x²(1+q²)].

Then X+Y+Z=−2log(1−r)−2r+y Σ_{n≥2} J(ny).
At zero J has limit 2 by series expansion, and at infinity it
vanishes. To see it decreases, multiply −J'(x) by
x³(1−q⁴)² exp(11x). The result before the exponential factor is

    (1−q²)²(1−q⁴)
    −2x(1−q²)²[q⁵(1+q²)+q²]
    −2x²q⁵(5+3q²)(1−q²)²
    +x³(12q⁶−4q¹⁰).

The routine derivative() expands the resulting exponential
polynomial as Σ a xᵏ exp(bx), indexed by k=0,…,3, and checks
nonnegative Taylor coefficients through degree 29. At degree 30
the leading term exp(11x) alone dominates all negative terms.
Each normalized negative contribution divided by the coefficient
of exp(11x) thereafter shrinks by a factor at most
9·31/(11·28)<1, or vanishes if b=0.

Thus yΣ J(ny)≤∫₀^∞ J <1.388. The script takes left rectangles of
width 1/2000 to x=5, enclosing exp(−1/2000) by two alternating sums
and propagating its powers by outward fixed-point multiplication.
The first term of J increases with q and the other terms decrease.
For x≥5 bound the first term by 2 exp(−6x)/(1−exp(−20)), drop
the negative term and integrate 1/(2x²). Use e>2.

## Finite radii and final comparisons

For 1/2≤r≤.999 we obtain M(r)²/r≤(7/25)(1−r)^{-4}.
On each s-cell [a,b], U(s³)≤U(b³) by maximum modulus, so it suffices to
check 2Y+4√(XZ)+4δ < log((7/25)/(b³(1−a³)⁴)) using s=b on the left.
The exact arithmetic in two_thirds.py checks 567 adjacent cells.
After N terms use geometric tails

    2y b^{6N}/[(1−b^{4N})(1−b⁶)],  2b^{3N}/[N(1−b³)],  1/(2yN)

for X,Y,Z respectively. The last follows by integration. For r≥.999
the integral bound gives U(r)≤−2log(1−r)−.550, hence the same M²/r
estimate with constant .334.

For p=2 apply double_tail.md with C=7/25 or .334 according to
radius. The bound on B(1/2) is 8C. Integration yields
B(r)≤(8/3)C+(2/3)C(1−r)^{−3}. The required comparison is thus
W(N)>C[1+4(1−r)³] at r=N/(N+3). Check at N=33 and N=2997 and
use monotonicity on the two ranges.

For p≥3 these same estimates imply M(r)≤(3/5)r/(1−r)² for r≥4/5.
The two checks for A=3/5 in compare() use (2) of tail.md starting at
r₀=4/5, replacing both occurrences of 20 by 5. For j≥30p one has
r=j/(j+2p−1)≥18/19 for p=3 and r≥15/16 otherwise.

For the remaining offsets the short proof in near_gap.md works with
31/100 replaced by 33/100, since 1−.33/4>.9. For p=2 use
cones.py intervals to 22 and then [22,30] with r=.88, λ=.75.
For p≥3 use the first two cones followed by [15p,30p] with
r=.9, λ=.6. The script verifies all 24 endpoints including the
new δ correction. Run python3 -B research-campaign/goldman/two_thirds.py.
These are exact arithmetic checks, not a Lean proof.

The asymptotic comparison for p=2 leaves little slack. Using
1.390 instead of 1.388 fails the .334 comparison at r=.999.
Better finite grids alone do not address the large first coefficient
or lower vanishing orders.
