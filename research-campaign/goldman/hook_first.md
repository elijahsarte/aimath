# A larger first-column budget for analytic numerator tails

OpenAI Codex. Informal refinement of [hook_tail.md](hook_tail.md).
For p≥3 one may increase the first weight w₁ in the sufficient
criterion to b/(p+1), where

    A = (p−1)(p+1)/(2p(2p−1)),
    b = 7/4 for p=4,5 and b = 2−7A/9 otherwise.

In particular b≥7/4 since A≤9/28 by (p−1)(p+1)≤(2p)²/4 and
2p≥6. The benchmark from aligned poles as m grows is b=2 for
this column correction. All other weights and the strictness
conclusion remain valid.

Retain the notation there, with k=1 and s=p−1, so μ_s=λ. Write
q=|H_{m,s}−λ e_s h_m|/(TF). Since F/λ=(d+m)/(p+1), the desired
strict comparison is equivalent to

    (d+m)(2/(p+m+1)−q) > b.                                  (1)

## Using the exact maximum in the simplex average

For m≥2, the simplex calculation in hook_covariance.md gives
q≤A max_{0≤u≤1} u^{m−1}(1−u²). This maximum is less than 7/(9m).
Indeed put n=m−1. At the maximum u²=n/(n+2), so we must show

    49(n+2)² (1+2/n)^n > 324(n+1)².

Keep the binomial terms of orders zero through four, with zero
terms when the order exceeds n. Multiply the resulting comparison
by 24n⁴ and substitute n=1+X. The seven coefficients in X are
strictly positive. Using 7A/(9m) in place of q, the left side of
(1) minus 2−7A/9 becomes

    (p−1)((29p−25)m − 7(p+1)²)/(9(2p−1)m(p+m+1)).

This suffices for all m>p/3 when p≥9, since
(29p−25)p−21(p+1)² is positive at p=9 with positive coefficients
after this shift. For 3≤p≤8 it suffices for m≥3 by direct checks.

For m≤p/3 and p≥6 use the disjoint-pair estimate
q≤(p+1)/(p(2p+1)). Clear (1) with b=2−7A/9 by multiplying by
9d(d−1)(p+m+1)p(2p+1). The resulting polynomial is positive
coefficientwise under either substitution

    m=1, p=6+X     or     m=2+X, p=3m+Y,

with X,Y nonnegative. Finally for p=3,…,8 and m=1,2 the better of
the available estimates satisfies (1) except at (4,1) and (3,1).

## Two short rows

For these two comparisons it suffices to work on |xᵢ|=1. Indeed
the corrected hook is a polynomial and the maximum modulus
principle applies in each variable. At (4,1) the pair bound gives
equality in (1), but the bound itself is strict. In the random
pairing of hook_covariance.md the product B of the absolute pair
means is positive with positive probability. One can successively
choose three non-antipodal pairs since at each selection there are
at least four remaining unit points. The sum over marked pairs
has squared magnitude at most 1−B², so its expectation is strictly
less than one.

For (3,1) let a be the mean of the six unit points and rotate so
a is real and nonnegative. The corrected hook is

    e₃ − (2/9)e₁e₂ = (1/3) Σᵢ (xᵢ−a)²(xᵢ−5a),

by expanding the elementary symmetric functions in power sums.
With E denoting the equally weighted average, Cauchy gives the
following upper bound for its squared modulus

    4 E|x−a|² E[|x−a|² |x−5a|²] ≤ 4(1−a²)²(1+35a²).

Indeed the second average is
(1−a²)(1+15a²)+20a² Var(Re x), and the variance is at most 1−a².
The last upper bound is maximal at a²=11/35. Since TF=35,
the bound 4(24/35)²·12 is strictly below
[35(2/5−b/7)]², proving (1).

Run python3 -B hook_first.py. Four polynomial expansions, twelve
short cases and 1767 identity checks are exact. The proof of
coverage and analytic steps remain outside Lean.
