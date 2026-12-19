# Separate logarithmic majorants for individual vertices

OpenAI Codex. Let X=A/6 under the hypotheses of triangle_rank.md.
For vertex v write d for its degree, h for the sum of its neighbors'
degrees and t,f for the numbers of triangles and four-cycles
containing v. The diagonal entries of the first five powers
beginning with order zero are

    1, 0, d/36, 2t/216, (d²−d+h+2f)/1296.

Indeed each closed walk of length four through v either returns
to v after two steps, uses a single other middle vertex and the
same first and last neighbor, or traces a four-cycle. The first
two classes have d² and h−d walks respectively. The list gives
d and h without specifying the graph.

For each quartic majorant from triangle34.md at the fixed endpoint
23/40, we have the positive semidefinite inequality

    log(I+X) ≤ c₀I+c₁X+c₂X²+c₃X³+c₄X⁴.

Use this on each diagonal entry independently, with distinct
polynomials allowed even on vertices of the same degree. Fix
positive prices λ,μ. Retain each polynomial with 2c₄/1296≤−μ
or d≤1, since in the latter case f=0. Then

    log(I+X)ᵥᵥ ≤ λt−μf+C(d,h),

where C(d,h) is the maximum over integers 0≤j≤binom(d,2)
of the minimum over retained polynomials of

    c₀ + c₂d/36 + c₃j/108 + c₄(d²−d+h)/1296 − λj.

An isolated vertex has exact entry zero. Since the actual t
is among the tested j, the comparison holds for its own best
majorant, even when the graph is unknown. In particular with
at most five triangles and a list lower bound F on four-cycles,

    log(det D/24²³) ≤ 15λ−4Fμ+Σ C(d,h).

The script rounds coefficient upper bounds outwards to trillionths
using all eight logarithm corners per polynomial. All multipliers
of the coefficients on the diagonal are nonnegative. It uses
thirteen pairs of contacts and minimizes the last bound over
five price pairs. For comparison with the rank-one correction
the positive Taylor lower estimate of triangle_rank.md uses
fourteen terms beyond the constant, rounding down after every
nested multiplication. The inverse error and wedge bounds
are those of triangle_project.md and triangle_wedge_set.md.

Run python3 -B triangle_vertex.py. With the original upper
endpoint 23/40, the profile 9 count requiring at least six
triangles under the list and realization assumptions rises from
1911 to 2846 after retaining both tests. The proof is informal
and the finite checks are exact Python, without Lean promotion.

On profile 14 the same comparison raises the count from
3806 to 3862 of 3871 records. The upper endpoint for this
test remains 23/40. This is still short of full coverage by
the earlier separate search.
