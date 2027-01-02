# Large rows reduced to a one-sided saddle estimate

OpenAI Codex. Informal conditional lemma. Assume the inputs through
(5) of star_power.md, including (2) of star_one.md. Work along a
putative failure sequence with m≥p^(1/10), d=p^o(1). The only
additional bounds needed here are

    h=mη ≤ K,    |M| ≤ |M*| − c h + o(h) + o(Δ+h),

with c positive absolute and K=p^o(1). The first assumption is
for the small-saddle regime. At v bounded below replace m by p
in h and throughout the loss assumption. An additive term
K p^(−1/10) Y² is allowed since (5) absorbs it. The conclusion
is a contradiction, with no exponential dependence on d.

Use A*−A=U+iV in the scaled variable and let |.|_d denote the
sum of absolute coefficients weighted by d^j through degree d.
The analytic estimates on a fixed small disk and Cauchy give

    u=|U|_d ≤ K(η+Y²/p²),    v₀=|V|_d ≤ K√E/p.

Indeed U starts with the slope discrepancy and V starts in degree
two. For degree j≥2 the geometric series costs O(p(d/p)²)
times the corresponding coefficient bound. Both norms are o(1).
By expanding exp(U)cos(V) and exp(U)sin(V), the real part of
exp(U+iV)−1 costs O(u+v₀²), and the imaginary part costs O(v₀).
These estimates use submultiplicativity in the truncated ring.

Apply star_transport.md to q* = H(exp(A*−A))q. The signed
functional defining Z has bounded norm on the factorial space,
by the formula for μ. Since ‖Im q‖≤K(√Δ+√E/p) we have

    |Re(Z*−Z)| ≤ K(η+Y²/p²+√(EΔ)/p)
                ≤ K(η+Δ/p).

Here E≤η, Y²≤K(Δ+η/p²), and 2√(EΔ)≤E+Δ.
This skips any need for a relative error bound on Im Z.

The signed interpolation identity of star_defect.md gives
Re M*=Re Z*. The coefficient ratios in star_transport.md,
|tₖ|≤K d^k, |Im tₖ|≤Y d^k and t₀=1+O(K/p²) imply
Re M*≥1/2 and |Im M*|≤K Y/(nv), since nv≥c' p^(1/10).
Consequently

    |M*| ≤ Re Z* + K Y²/(nv)²
         ≤ R−Δ + K p^(−1/10)(h+Δ).

Substitution rules out strict failure. If h+Δ=0 the error
bounds are understood as zero, and the same conclusion follows.
This isolates the remaining uniform saddle estimate and the
earlier analytic assumptions. It does not establish either.

star_absorb.py checks rational majorants for the truncated real
and imaginary transport operators on signed perturbations and
the terminal absorption inequalities. No Lean promotion.
