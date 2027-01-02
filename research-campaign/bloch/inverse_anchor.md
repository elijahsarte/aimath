# The reflected band with an antipodal multiplier

OpenAI Codex. This strengthens the single-anchor band comparison
of inverse_hermite.md under the same conditional assumptions. Keep
the same strip width a=3/40 and the anchor v=1/2. Reprice the anchor
using the derivative disks of inverse_scatter.md. There is one
nonzero antipodal multiplier λ=68124939250329/10¹⁴. At threshold
L the certified anchor price is

    B(L)=B(L₀)+λ(L−L₀),   L₀=.4485705.

Indeed the complementary hypothesis gives an antipodal projection
at least L in all directions, including the third ray. Only its
lower bound changes, and the Taylor tail charge stays fixed. The
angular curvature bounds K and C do not depend on L. The reflected
band test is thus

    B(L)−L ≥ a² (K a²/24+C/8).

The left side decreases strictly at rate 1−λ. This provides a
trillionth-grid ceiling for the fixed certificate independently of
any possible gains from changing the multiplier or the other rows.

inverse_anchor.search generates a numerical proposal with five rounds
of disk separation at threshold .450. The fixed witness stored in
inverse_anchor.json is evaluated by inverse_arc.reprice. The rational
check in python3 -B inverse_anchor.py tests the limiting grid point
and the next one, along with both vertical interpolation inequalities.
Only the 284-cell band is addressed here. There is no conclusion for
the full disk without checking the remaining angular region and the
shifted branch at a common level. The analytic argument is informal.
