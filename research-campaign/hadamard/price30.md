# Integer prices for incomplete Gram matrices

OpenAI Codex. Informal derivation and exact arithmetic checks.
Use the fixed exceptional assignments of even30.md, with unfilled
adjacency among ordinary vertices only. Let a be the original degree
vector, d the unfilled degrees, m their half sum, F the fixed graph
and G=24I−J+4F. Define

    T = G−4 diag(d)+4ddᵀ/m,    W = G+4 diag(d).

By conditioned_gram.md, T≤R≤W and E=R−T satisfies 0≤E≤2T, since
aᵢ+dᵢ≤6. We can also use T≥4I. Indeed T dominates the matrix at
empty F, so it is enough to show D+4aaᵀ/30≥J, where D=20I−4 diag(a).
The inverse quadratic form of D+4aaᵀ/30 at the constant vector is

    Σ 1/Dᵢ − (Σ aᵢ/Dᵢ)²/(30/4+Σ aᵢ²/Dᵢ).

The script verifies this is below one for each occurring profile by
exact rational arithmetic. Cauchy gives the claim.

## Upper and lower tests

For any trial q and symmetric matrix M write
f(M)=23−2rᵀq+qᵀMq. A sign realization must have rᵀR⁻¹r=23 and
therefore f(R)=‖Rq−r‖² in the inverse R norm. In particular

    f(W) ≥ qᵀ(W−R)q = 4 Σ edges (qᵢ−qⱼ)²,

where all edge sums in this note concern only unfilled pairs. For
the lower test set e=Tq−r and s=qᵀEq. Since E≤2R/3,

    f(T)+s = ‖e+Eq‖² in the inverse R norm
           ≤ (1+1/t)‖e‖²/4 + (1+t)2s/3,

for arbitrary positive t, with the last norm Euclidean. Rearranging
bounds f(T)+(1−2t)s/3 from above. At t=1/8 and 1/512 the coefficients
of s are 1/4 and 85/256. Also f(T)≤‖e‖²/4 directly since T≤R.

We have s=4 Σ edges (qᵢ+qⱼ−dᵀq/m)². To bound either edge sum from
below, take for each vertex i its dᵢ smallest incident costs among
distinct possible neighbors of positive unfilled degree. Sum these
minima and halve the result. If there are too few such neighbors, no
simple graph is possible. For s a second lower estimate pairs the
sorted list of all q stubs with the reverse list. This minimizes the
sum of products, while all non-product terms stay fixed. Use the
larger bound. Exact simple-edge capacities can strengthen the earlier
rearrangement test when the latter matches a vertex to itself.

## Exact replay

Run `python3 -B price30.py`. The C++ code chooses q by a floating
point triangular solve, separately for each of W and T. The decision
uses only its rounded integer coordinates with denominator S=2²⁸.
No rounded inverse, determinant or eigenvalue sign enters the proof.
The code stores mS² f as score and m²S²‖e‖² as error. The doubled
edge costs in loss and rearr are scaled by m²S² before multiplying
by four in the quadratic forms. Thus s≥2 max(loss,rearr)/(m²S²).
The two tests use 4m score + 2 max(loss,rearr) and
256m score + 170 max(loss,rearr), respectively, against 9 error
and 32832 error.

Assertions check |Sqᵢ|<2³², |rᵢ|≤7, dᵢ≤3, m≤30 and |Gᵢⱼ|≤24.
The scaled matrix entries are below 2¹¹ in magnitude. A row product
and its residual are below 2⁴⁹. The unscaled integer edge differences
after centering are below 2⁴⁰. All these fit signed 64 bits. Scores
are below 2⁸⁷ and sums of squared residuals below 2¹⁰³. All quadratic
comparisons, including the factor 32832, fit signed 128 bits.

The first two direct tests discard 7,847 and 45,445 assignments,
respectively. The upper simple-neighbor improvement removes 2,610
more and the two lower refinements remove 12,244 and 3,602. The
77,058 survivors account for 141,617,062,437 recursive outputs.
Floating-point search differences may affect which candidates
receive a certificate. Each exclusion uses the displayed integer
inequalities on its actual trial vector. This run does not use the
dual filter, and the unpruned and screened counts include any
repetitions in the cell recursion.
