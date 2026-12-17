# Shifted arc control from the normalized double zero

OpenAI Codex. Informal proof under the existing derivative normalization,
shifted sample construction, reflection, and angular interpolation hypotheses.

Write a=1−b² and assume f′(0)=1 and |f′(z)|≤1/(1−|z|²).
Differentiating (1−|z|²)²|f′(z)|² at its maximum 0 gives f″(0)=0.
Then F(w)=a f′(bw) maps the open disk into the open disk. The automorphism

    G(w)=(F(w)−a)/(1−aF(w))

has a double zero and equals w²h(w) for |h|≤1 by Schwarz's lemma twice.
For r=|w| and t=|h(w)|, Schwarz–Pick (or a constant boundary h) gives

    |F′|/(1−|F|²) = |G′|/(1−|G|²)
                    ≤ (2rt+r²(1−t²)/(1−r²))/(1−r⁴t²)
                    ≤ 2r/(1−r⁴).

After multiplication by (1−r⁴)(1−r⁴t²), the difference in the last
inequality factors as

    r(1−t)[2+2r⁴t−r(1+r²)(1+t)].

The bracket is affine in t. Its values at 0 and 1 are respectively
2−r−r³ and 2(1−r)(1−r³), both positive. This proves the bound.

For z=bw with |z|≤q<b we therefore have

    |f″(z)| ≤ K(1−a²|f′(z)|²),   K=2q/[b²a(1−q⁴/b⁴)].

The factor over ordinary Schwarz–Pick is 2(q/b)/(1+(q/b)²), strictly
below one. In contrast to the earlier origin-centered argument, the
source here is a shifted circle z=A₀+Su, u=exp(iθ). For target center C,
the radial projection y=Re((f(z)−C) conjugate(u)) satisfies
y″+y=Re(S f′(z)−S²u f″(z)). Completing the square in |f′(z)| gives

    y″ + y ≤ S²K + 1/(4Ka²).

The reflected arc partition stays within single quadrants, so |z| is
monotone on each arc. The script rounds the larger endpoint modulus
upward on a 10⁻⁸ grid and uses it as q. The bound on |f″| is increasing
in q. The script maximizes the quadratic only after choosing this q.
It minimizes the resulting cap over the old bound and 44 rational
choices of b. It keeps all existing sample duals, widths and the
unequal-endpoint test from mirrored_shift.py.

The target .448602291402 is unchanged. The shifted gate at vertical
offset 13406419303/250000000000 now accepts the stronger antipodal
threshold .448602292402. On the complementary branch this lifts every
nonnegative-multiplier dual by the threshold increase times its total
multiplier. All previous lower bounds for the weaker branch remain
valid there. For fixed-v bridges anchored at t=0 the edge lower bound
can likewise be raised to .448602292402. These implications assume the
existing dichotomy and analytic reductions. No numerical upper exclusion
for the new gate follows from the earlier grid obstruction.
