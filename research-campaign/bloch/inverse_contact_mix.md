# Pricing both middle arcs and an independent slope

OpenAI Codex. Informal analysis under the hypotheses and notation
of inverse_contact_tail.md. The new test uses the fact that
both sampled prices must hold for the same centered projection q.

## Two more center invariant quantities

Put X=(q(π/2)−q(−π/2))/2. Write c=cos θ and s=sin θ. Then

    H=q(θ)+cD−sX,    I=q′(θ)−sD−cX

are unchanged by centering. Indeed for a first harmonic
a cos t+b sin t, D=−a and X=b. Let

    Y(t)=10 M(t,0)+6 M(t,.232).

The three rows of inverse_contact_mix.py prove

    A+E+ξ(C+D)+Y(t)−λ(E−S)−μ(H−.447)−η(I−.00055) < P.

Use ξ=.0025 and the following parameters. In each row
θ=2 atan(d/2000), so c and s are rational.

| t | d | P |
|---:|---:|---:|
| .089939 | 90 | 31.7780 |
| .094929 | 95 | 31.7701 |
| .100914 | 101 | 31.7571 |

The script checks |t−θ|<10⁻⁶ at every node. The three prices
use separate λ,μ,η and 38 complex derivative supports proposed
numerically and then checked using exact rational arithmetic.
Use the coefficients of the two preceding mean arguments, with
the value and slope terms now contributing

    −μ [exp(ikθ)−k sₖ c−i sₖ s]/(k+1)
    −η [ik exp(ikθ)+k sₖ s−i sₖ c]/(k+1)

after removing R times Rᵏ. Here sₖ=sin(kπ/2). The constant is
17R+λ(S−R)+μ(.447−R)+η(.00055). Multiply the previous moment
error by 16. For k≥360 the moment approximations vanish and
the same 2k² majorant holds using λ<70, |μ|<3, |η|<2.

## The two-sided comparison

For the actual contacts, |X|≤KG²/4 since both perpendicular
values lie between m and m+KG²/2. Also D≥−KG by integration
from the minima. The code checks μ<0 and μc−ηs−ξ<0, so the
upper bound on Y(t) may use D=−KG and q(θ)=F in their
respective terms. Use |q′(θ)|≤3.714(|t−α|+10⁻⁶), since
q′(α)=0. As in the mean test substitute the lower bound for
A+ξC and upper bound for E. Interpolate the resulting values
to the interval for α with 16 times the previous error bound.
Changing the second endpoint from .232 to the actual angle β
of the sample (.35,.975) costs at most 6(20/3)|β−.232|.

Conversely let a sample have middle angle b, middle weight w
and uniform price v. Rotate by −l(b−α) with l=7w/8. Let r
be the sampled gap minus the contact gap and z=b−α. The two
outer displacements are r−lz and −r−lz. Bound their weighted
cost O as in the signed rotation of inverse_contact_tail.md
using intervals for r and z, taking q(0)≤L+Kα²/2 for the
perpendicular curvature price.

The weighted middle cost is bounded by

    w(1−l)² z² [M(α,b)−F+Vl|z|/3]/2.

Indeed the rotation shifts the integrand's argument by at most
l|z|(1−v′) at integration variable v′, with weight 2v′.
Use |q‴|≤V on the q″ term and q≥F. The unrotated comparison
implies M(α,b)≥F by minimality. Replacing |z| by an upper bound
Z>0 therefore shows

    M(α,b) ≥ F+max(0,2(v−L−O)/(w(1−l)² Z²)−VlZ/3).

Take the maximum over the zero-angle samples and combine with
the analogous bound at β. If their weighted sum exceeds the
interpolated upper bound, the box is impossible.

## Evidence

Run python3 -B inverse_contact_mix.py for reconstruction. At
.452749 the exact Python eastern cover used 38 ordinary, four
midpoint, 19 earlier integrated, zero separately rotated, 35
second-arc and 94 mixed leaves. At .4527495 a box remains near
(.38813,.98997). The comparison retains the preceding western,
interior, shifted and Hermite checks. The global comparison is
conditional. No Lean promotion.
