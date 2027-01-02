# Eliminating the perpendicular value in the curvature price

OpenAI Codex. Informal comparison under the assumptions of
inverse_contact_profile.md. Let E be the mean of the two
perpendicular values, and g∈[g₀,G] the actual angular gap
of the outer contacts from the perpendicular pair. Let
L=.4527515, assume F≤m<L<S≤E, and keep ξ=.0025. Write

    R₀=WG²/4 + V max{|2g₀/3−ξ|, |2G/3−ξ|}.

In the proof of inverse_contact_perp.md we can retain E
until after the support test. Indeed g>0 and

    A+ξC ≥ 2(E−m)/g² − R₀ ≥ 2(E−L)/G² − R₀.

Thus for every λ satisfying (λ−1)G²≤2,

    (λ−1)(E−S) − (A+ξC) ≤ R₀ − 2(S−L)/G².

This permits arbitrarily large λ as G tends to zero. It
removes the previous loss (λ−1)(L+KG²/2−S) completely.
The code checks the displayed condition for every applied
support row. It retains the separate slope and derivative
bounds and the common tangent of inverse_contact_pairmean.md.

## New supports

Use the price of inverse_contact_pairmean.md with the term
−μ(H−.44735) in place of −μ(H−.447). The constant in
the coefficient comparison changes accordingly. Here are
the six new rational bounds, with the same angle convention
as in inverse_contact_profile.md.

| Angle t | d | Upper bound P |
|---:|---:|---:|
| 0.084949 | 85 | 22.5522 |
| 0.088941 | 89 | 22.3920 |
| 0.092933 | 93 | 22.2170 |
| 0.096924 | 97 | 21.9972 |
| 0.100914 | 101 | 21.7283 |
| 0.104904 | 105 | 21.4213 |

For k≥360 use the broad bounds 1<λ<50000, 0<μ<5000 and
|η|,|χ|<500. The former estimate of the absolute coefficient
becomes

    k(1+k/400)+50000/(k+1)+5000+500·2+500 < 2k².

Use the largest actual |η| for replacing θ by t and for the
slope interpolation error. These 42-support prices use
numerical proposals rechecked with rational arithmetic.

## Evidence

Run python3 -B inverse_contact_coupled.py. The exact eastern
Python component on the prior validated input recomputes six
support costs, transferred and joint prices and the cover of
48 ordinary, two midpoint, eleven earlier integrated, zero
separately rotated, one second-arc and 19 coupled leaves.
At .452752 a box remains near (.38999,.99154). The global
comparison at .4527515 is conditional on the earlier western,
interior, shifted and Hermite arguments. No Lean promotion.
