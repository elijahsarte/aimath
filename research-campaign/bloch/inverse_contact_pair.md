# A joint curvature estimate at two nearby antipodes

OpenAI Codex. Under the large-antipodal assumptions of
inverse_contact.md take S=.452085. At angles θ−d and θ+π+d
the average of the two second derivatives of p is below 1.693
when |d|≤.01. For |d|≤.009 the bound is 1.692. The implication
for contacts is informal. The dual comparisons use exact Python.

## Proof on paper

Let g(z)=f′(exp(iθ)z) with coefficients bₖ. Multiply the kth
coefficient by

    Hₖ=(exp(−ikd)+(−1)ᵏ exp(ikd))/2.

This amounts to averaging two rotations of the derivative.
Consequently the resulting function still obeys the derivative
envelope at every point. On even k we have |Hₖ|≤1. On odd k
we have |Hₖ|≤min(1,k|d|). Retain the latter gain in the residual
penalty even when it is small.

Let A be the mean of the antipodal projections at θ−d and θ+d.
It is at least S by hypothesis. Add λ(A−S) to the averaged
second derivative, with λ≥0. Only the even terms of the
projection survive this added term. After subtracting λ(R−S)
and dividing by R the expression is now the real part of

    Σ_{k≥2} bₖ Hₖ (−k²+λ 1_{k even}) Rᵏ/(k+1).

Use the nine derivative supports of inverse_contact_pair.py
on the averaged derivative. Their charges remain those of
inverse_slope_disks.md. For sample pairs (zⱼ,wⱼ) the resulting
residual coefficients are

    Hₖ [(−k²+λ 1_{k even}) Rᵏ/(k+1) − Σⱼ wⱼ zⱼᵏ].

Bound the moduli with the two parity rules and apply the
Parseval argument to bₖ, using |b₂|≤1. At k≥180 the target factor
is at most k in absolute value, so the geometric tail calculation
for the one-sided second derivative remains valid. The exact
rational dual includes one real sample and four conjugate pairs.
The proposal used simplex minimization over the radius, the
multiplier λ and the sample coordinates and charges.

## Consequences at a maximizing center

Use the midpoint argument in inverse_contact.md. The two Taylor
remainders can be integrated together. At equal distances s
toward the midpoint directions the two curvatures are evaluated
with d=δ−s, so the entire average is controlled throughout the
integration. Thus

    S ≤ m + M δ²/2 + .253 δ³/3

with M=1.693 up to δ=.01. In particular m<.452 forces each
contact gap deficit to exceed .02.

For the canonical domain at v≥39/40 the shortest gap condition
forces t<.41683. Here δ≤t(1−v)/(1+t²v)<.009. Applying the smaller
cap M=1.692 gives m>.45201775, improving .45201275 for this region.
These are necessary contact conditions, not uniform prices for
interpolation. The separate cases with no balancing triple are
handled as in inverse_disk.md. Run python3 -B inverse_contact_pair.py.
