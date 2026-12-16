# All rows for sextics via a coupled two-step lift

**Informal theorem.** Every complex polynomial of degree at most
six in a normalized univalent real-coefficient function φ satisfies
the Goodman inequalities at parameter six. This extends quintic_lift.md
and handles a column where the uncoupled reciprocal budget fails
even at large offsets.

Use the basis normalization of quintic_lift.md. From
typical_columns.md and the quintic theorem only the column
f=P(φ)=z+O(z⁷) remains. Rotate by a half-turn if necessary so
x=[z²]φ≥0. As before φ=zh, ψ=1/h, δ=2−x, V≤4δ, ψ₁=−x,
ψ₂=1−V. The Schur compression in typical_columns.md gives a
probability law on −2≤y≤2 with

    ψᵢ=−V E U_{i−2}(y)     (i≥3),

by taking the spectral measure at the normalized vector b. When
V=0 the choice of law is immaterial.

## Area regime

First take δ≥3/20 or V≥3/10. Apply quintic_lift.md to g=f/φ.
At offset a≥1 write A,B,C,E,F for the five weights with parameter
five, row 5+a and increasing index. At a=1,

    (C²/2+E²/3+F²/4+1/5) ≤ B²/4,      A/B≥4/5.

Both hold at every a replacing 1/5 by 1/(a+4), by monotonicity
of ratios as in quintic_lift.md. Therefore the charge for
|g_{5+a}−ψ_{5+a}| from indices two onward is at most

    B [ |1−V| + √(2V−V²)/2 ]

by the area inequality. This is at most B√(5/4)≤B+3A/20.
If δ<3/20 and V≥3/10, then V<3/5 and √(2V−V²)/2≤6V/5,
so the bound is at most B+BV/5≤B+Aδ. Thus in both cases the
whole charge is ≤2A+B as required by the one-step argument.

## Two steps in the remaining regime

Assume 37/20≤x≤2 and 0≤V≤3/10. Set

    u=(f−φ)/φ²,     W=ψ²−ψ.

Then u is a polynomial of degree at most four in φ and
u=W/z+O(z⁵). Thus for j≥1

    b_{6+j}=Σ_{a=1}^j [z^{j−a}] h² · (u_{4+a}−W_{5+a}).

Use new weights A,B,C,E for parameter four, row 4+a, at indices
one through four. We prove

    A|W₂|+B|W₃|+C|W₄|+E|W₅|+|W_{5+a}| ≤ 5A+4B+C.       (1)

This suffices by the quartic theorem and |[z^l]h²|≤binom(l+3,3).
Indeed the convolution of those binomials with 5A+4B+C gives
exactly the target weight. To see this, iterate the identity in
lifting.md twice at deficits five and then four and three. The
first step gives twice the lower index-one column plus its
index-two column, convolved with the sequence l+1. The second
gives 2(2A+B)+(A+2B+C), again convolved with l+1. No residual
initial terms occur for these deficits.

For every a the ratios obey B/A≥1, C/A≤9/14, E/A≤4/21,
using the limit for B/A and a=1 for the others. Also

    |W_{5+a}| ≤ V [a+4 +4(a+3)+binom(a+4,3)] ≤ (3/4)VA.

For the convolution in W at degree n=5+a all terms with
2≤i≤n−2 have at least one index ≥3. Hence their sum in modulus
is at most V Σ(i−1)(n−i−1)=V binom(n−1,3). The indices zero
and one give the two linear terms. At a=1 the bracket is 31,
A=42, and the ratio decreases since A contains the increasing
product a(a+1)(a+2), growing at least as fast as each term.

Here W₂=x²+1−V and W₃=−2x(1−V)−V E y<0. Consequently

    |W₂|−5 ≤ −(19/10)V,
    |W₃|−4 ≤ V E [y−2x−1/2] ≤ 0,

using δ≥V/4. Expansion of the next two coefficients yields

    W₄=1+V E Z,    Z=−1−y²+2xy+V,
    W₅=V E R,      R=−y³+2xy²+2Vy−2x.

For V>0 put Z'=−Z−40/3+(200/9)V. The tangent upper bound
for −2/V at V=3/10 gives

    |W₄|−1 ≤ V E max(0,Z,Z').

This also holds for V=0 directly. After subtracting the right
side of (1), the difference is at most AV times the expectation
of the maximum of the six expressions

    −19/10+y−2x−1/2 + (9/14) S + (4/21) T R + 3/4,

where S is 0, Z or Z' and T=±1. All are strictly negative on
the entire box. Each is affine separately in x and V, so only
their four endpoint pairs are needed. For each of these 24 cubics
in y the script checks the degree-three Bernstein coefficients
on the eight successive half-unit intervals from −2 to 2. The
largest of all 768 exact rational coefficients is −4/21. Since
the Bernstein basis is nonnegative and sums to one this proves
(1) on the box and completes the argument.

Run python3 -B research-campaign/goldman/sextic_lift.py.
It also checks the area constants and 100 exact coupled row
identities and budgets. This theorem has no Lean formalization.
