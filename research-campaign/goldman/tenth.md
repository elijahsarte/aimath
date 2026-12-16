# Keeping the quadratic cost of the first logarithmic coefficient

**Informal theorem with exact scalar verification.** Suppose p≥3 and f is
analytic and at most p-valent on the open unit disk, with leading term
bₚ zᵖ. If |bₚ₊₁|≤p|bₚ|/10, every Goodman inequality above p is strict.
For p=2 the earlier 3/100 bound in two_thirds.md remains in force.

Normalize bₚ=1. Write δ=1/10. Offset one is immediate. For 2≤j≤p
use near_gap.md with r=j/(4p). The majorant B is at most .36r since
r/√(1−r²)≤1/√15<.26. Then 1−.36/4>.9 suffices as before.
For p≤j≤30p the three p≥3 cones of two_thirds.md still work with
δ=.1 in place of .03. The script checks both endpoints for p=3,4,5,
so log concavity and addition as in cones.md finish these offsets.

## Two growth ranges

Use M,U,L and the averaged moments of two_thirds.md. Put R=.999.
For .5≤u≤R the same 567 cells give

    M(u) ≤ .610 √u (1−u)⁻².

Indeed the upper bound on U increases by at most 2(.10−.03)=.14,
and .610² exp(.72) > .28 e by a positive Taylor sum and e<2.72.

For R≤u<1 take multiplier β=1. Before completing squares the first
term, with a=|l₁|≤δ, contributes at most

    (u+m₁)a−m₂a²/2 ≤ 2δ−R²δ²/2,

since all averaged radii are ≥u and 2a−R²a²/2 increases up to δ.
The decreasing kernel integral bound for n≥2 now gives

    U(u) ≤ −2 log(1−u)−2R+1.388+.2−R²/200.

Thus M(u)≤.661 u (1−u)⁻² by another Taylor comparison. Dropping
the quadratic term would lose the .661 constant.

## Integrating before rounding the radius

For j≥30p put m=2p−1 and r=j/(j+m)≥15/16. Choose
(A,B)=(.610,.631) for r≤R and (.661,.662) otherwise.
Throughout .5≤u≤r we have M(u)≤A√u (1−u)⁻², with A/√r≤B.
Use F from tail.md. Integrating (uᵖF(u))'≤p M(u)ᵖ/u from .5,
using .5ᵖ F(.5)≤M(.5)ᵖ and u^{p/2−1}≤r^{p/2−1}, gives

    |bₚ₊ⱼ| rʲ (1−r)ᵐ ≤ F(r)(1−r)ᵐ
      ≤ (A/√r)ᵖ [(8/r)^{p/2} (1−r)ᵐ + p/(mr)].

Since 8/r<9, bound the bracket by 27(1−r)⁵+3/(5r) at p=3.
For p≥4 use 81(1−r)⁷+4/(7r), since 9(1−r)²<1.
As in tail.md, compare the resulting bound at p=3 with
5⁵/(5! e⁵), and at p=4 with 1/(e√7). Both comparisons persist
throughout each range by evaluation at its lower endpoint. For
higher p the second comparison persists by 9B²<7.

Run python3 -B research-campaign/goldman/tenth.py. The script reuses
the earlier derivative, integral and radial checks. The analytic
argument has no Lean certification. This approach still leaves a
smaller admissible neighborhood for p=2 because the last asymptotic
coefficient comparison there is more restrictive.
