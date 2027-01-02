# Scaling the inactive sites before charging fixed edges

OpenAI Codex. Informal strengthening of price_diagonal.md for the
order-23 profiles 9 and 14. Write A for positive residual demand
and I for its complement. For each inactive j let ℓⱼ,bⱼ be its
fixed neighbor counts in A and I, and write vⱼ=|aⱼ−3|. Extend
v by zero on A since active vertices have original degree three.
The original total degree is 60 and there are at most two sites
of degree four, with no greater degree. Therefore Σv≤13.

## Inactive row bounds

For any positive t indexed by I put

    Mⱼ = 24tⱼ − 4 Σ_{k∈I, jk fixed} tₖ − (16/263)vⱼ Σ_{k∈I}vₖtₖ.

Require Mⱼ≥0 on I and strict positivity when ℓⱼ>0. Improve the
active diagonal in the earlier note to

    Dᵢ = 24 − 4dᵢ − Σ_{j fixed adjacent to i} 16ℓⱼtⱼ/Mⱼ.

Indeed in h=u+c1, u perpendicular to 1, the completion of the c
square loses 16(aᵀu)²/263. By weighted Cauchy, this is at most
(16/263)(Σvₖtₖ)(Σvⱼuⱼ²/tⱼ). Each fixed inactive edge jk can
cost at most 4(tₖuⱼ²/tⱼ + tⱼuₖ²/tₖ). Thus the inactive diagonal
after those charges is at least Mⱼ/tⱼ. Divide this equally among
the ℓⱼ active incidences if any. Completing each square costs
16ℓⱼtⱼ/Mⱼ on the active endpoint, proving the formula.

## A monotone choice

Start with every t equal to one. Each Mⱼ is positive since
24−16−16·3·13/263>0. Freeze tⱼ=1 wherever ℓⱼ>0. At all other
sites simultaneously replace tⱼ by tⱼ−Mⱼ/24 rounded upwards
to a positive multiple of 2⁻²⁰. This lies between zero and the
previous tⱼ inclusive, strictly positive, and satisfies Mⱼ≥0
when the other coordinates keep their old values. Decreasing
those coordinates can only increase Mⱼ. At attached sites the
margin increases weakly from at least 24−4bⱼ−16·2·13/263,
strictly above the earlier 22−4bⱼ. Thus every chosen Dᵢ
improves weakly over the previous diagonal. Even after rounding
each charge up to a multiple of 2⁻²⁰ this comparison holds. The
gain per incidence before rounding exceeds 16(2−416/263)/24²,
which is larger than 2⁻²⁰.

price_jacobi.hpp runs eight simultaneous updates in integers
scaled by 2²⁰ and 263. The largest charge numerator is at most
16·4·263·2⁴⁰, below signed 64-bit capacity. The final penalty
coefficient is ceil(49152/Dᵢ) as before. Run python3 -B
price_jacobi_audit.py for direct rational checks on the first
100 eligible fixed assignments sampled one per row from each
profile. No Lean promotion or complete list-count claim.

The rational replay passed both sets of 100. Improvements survived
integer rounding at 407 active coordinates on profile 9 and 569 on
profile 14.
