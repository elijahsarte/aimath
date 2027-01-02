# Square-root defect range under the analytic comparison lemmas

OpenAI Codex. Proposed informal theorem for independent audit.
Assume the Blaschke, angular and saddle comparisons cited in
star_sqrt_local.md, star_even_log.md and star_vanish.md and
the saturated theorem of star_all.md. Then there is an absolute
c>0 such that for all sufficiently large integers p, every
Goodman row holds for functions of vanishing order ≥p−c√p.
There is no effective threshold here. The unrestricted problem
remains open.

Otherwise take p≥j with defect d≤√p/j and a strict failure,
then let j→∞. Strict dilation as in star_power.md permits
working past the closed disk. Exclude d=0 by the saturated
case and use the localization, notation and subsequences of
star_sqrt_local.md. In particular Δ=R−|Z|≥0. Write η=|e|+E
as in star_uniform_energy.md and θ=C d Y/p, Y≤C.

## J=m+d=o(√p)

Use star_sqrt_local for the initial comparison and phase.
Set

    ε=J²/p,   α=m/J,   X=mη+Δ,   ξ=√(X/α).

We have |e|≤C J/p and η≤C J/p by the energy inequality.
Thus ξ²=Jη+Δ/α≤Cε=o(1). By (3) of star_sqrt_local,

    ‖Im q‖+Y+|sin φ| ≤ C ξ,    θ²≤C(d/p)² ξ².

We claim the following error bound at fixed q,

    M−Z = −m e t₀ + G,
    |Re G| ≤ C α ε ξ²,       |Im G| ≤ C α ε ξ.                  (1)

Use the exact interpolation identity and the exponential segment
Aₓ=A*+x(A−A*) from star_power_small.md. Throughout this segment
the real nonlinear derivative has absolute series norm at J
bounded by C ε ξ² and the imaginary derivative by C ε ξ.
Indeed the local estimates give C ε(η+θ²) and C ε√E
respectively, by summing the geometric coefficient bounds.
The linear derivative is −e u. Thus the full derivative costs
O(ξ²) in real part and O(ε ξ) in imaginary part since J|e|≤ξ².
Both exponential families have factorial bound two through J,
differ from exp(±u) by O(ε) in this bound and have imaginary
cost O(ε ξ). These facts follow by factoring out exp(±u)
and using the absolute series norm at J for the remaining
exponent. The factorial costs of derivatives along the segment
are O(ξ²) in real part and O(ε ξ) in imaginary part.

By (2) of star_sqrt_local, the l-th partial derivative of Cᵢ
has factorial cost ≤4l α J^l. The imaginary part of the same
derivative gains a factor O(ε ξ) by its two-factor formula.
In the nonlinear direction, summing l≥2 by the same geometric
bounds, with an additional l absorbed in the sum, gives total
cost C α ε ξ after multiplication by q. The real cost is
C α ε ξ² by pairing the imaginary direction with either Im q
or the imaginary derivative kernel.

In the linear direction the derivative equals exactly

    −e (n^m/Nₘ) aₘ₋₁(x) u₀(x),   uₖ(x)=Σ_{i≥k} qᵢ b′ᵢ₋ₖ(x).

The middle factor including aₘ₋₁ is m(1+O(ε)), and
u₀(x)=t₀+O(ε) by the factorial estimates and u₀(1)=t₀.
Hence the full linear error costs C ε mη≤C α ε ξ².

Finally in the positive-mode expression P(x) of star_power_small,
the factors uₖ/d^k and (m−k)! aₘ₋ₖ have bounded size, imaginary
part O(ξ), and derivatives O(ξ²) in real part and O(ξ) in
imaginary part. These follow from the preceding factorial
estimates by inversion, using ‖Im q‖≤C ξ. Thus the changes
in P cost C (md/n²) times ξ² and ξ respectively by geometric
summation. Conjugating tₖ in P(1) incurs the same bounds since
its change is imaginary. As md/n²≤α ε this proves (1).

Now |Z|≥c α by localization and Δ≤C α ε. The tangent upper
bound for the square root gives

    |M| ≤ |Z| + Re(exp(−iφ)(M−Z)) + |M−Z|²/(2|Z|).

The last term costs O(α(ξ⁴+ε² ξ²))=o(X). The projected
error in (1) is O(ε X) by the sine bound. The main term costs
at most −c mη+O(m θ²) by cos φ→1, t₀≥1 and the energy lemma.
But m θ²≤C J(d/p)² X=o(X). Thus |M|≤R−c′ X+o(X),
contradicting strict failure also at X=0, where all errors vanish.

## m/d→∞

Use this regime for sequences outside the small-row argument.
Here nv/d→∞. By localization c≤R≤C, |tₖ|≤C d^k, and

    Y²+‖Im q‖² ≤ C (Δ+(d²/p)² E) ≤ C(Δ+η).

Pass to either v→0 or v≥v₀>0. Set h=mη in the first case,
h=pη in the second, and X=h+Δ. In either case pθ²=o(X)
since d²/p=o(1), and pθ²=o(1) by the initial bound on Y.

For positive limiting radii the estimate of star_even_log.md
already gives h=O(1) by c≤R<|M| and Re M*=1+o(1). For v→0
the absolute kernel, normalized integral and exponent estimates
of star_vanish.md apply with ‖B−1‖∞=o(1), by the geometric
series in d/(nv). Its crude comparison first gives η=o(1)
using R≥c, log m=o(m) and v→0. Completing the square then
costs C[h(η+v²)+m v²θ⁴] in the exponent, giving h=O(1)
directly by the same lower bound.

In the absolute series norm at d the real and imaginary parts
of A*−A cost C(dη+d²θ²/p) and C d²√η/p respectively. They
are o(1) by the bound on h, since d/m and d²/p tend to zero.
Real transport as in star_absorb.md gives

    |Re(Z*−Z)| ≤ C(dη + d²θ²/p + (d²/p)²η
                      + (d²/p)√η ‖Im q‖) = o(X).

Here the factorial norm of q is bounded and its imaginary norm
is O(√X). Thus Re M*=Re Z*≤R−Δ+o(X). This suffices for the
positive-radius contradiction since R exp(c h)≥R+c′ h.

For v→0 the norm of the odd Laurent part on the saddle circle
and the size of Im M* are ≤C d Y/(nv) by the ratio bounds of
star_transport.md. Consequently |M*|≤Re M*+o(X). Apply the
expansion of star_vanish.md. The even contribution costs
C√m(η+vθ²)=o(X). The quadratic remainder costs
C[h(η+v²)+m v²θ⁴]=o(X). Pairing the imaginary contribution
with the odd Laurent part or with Im M* costs at most
C v√h dY/(nv)=O((d/n) X)=o(X), and its square costs
O(v²h)=o(X). The exponential prefactor is bounded by
exp(−c h)+O(mθ²). Since h is bounded and the comparison
modulus tends to one, |M|≤R−Δ−c′h+o(X), again impossible.
All errors are zero at X=0. This completes the conditional
argument.

The exact finite checks in star_sqrt.py test the improved
coefficient bounds and scalar scales. They are separate from
the informal analytic estimates.
