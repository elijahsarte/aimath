# Curvature paid for by the perpendicular antipodal average

OpenAI Codex. Informal lemma in the analytic setting of
inverse_contact_chord.md. Write E(α) for the average projection
at α+π/2 and α−π/2. We prove

    E(α) ≤ .48   implies   p″(α)+p(α) < 2.044.

The unconditional upper bound B=2.17184 still holds everywhere.

## A joint support functional

Rotate to α=0 and write the derivative as 1+Σ bₖ zᵏ as in
inverse_contact_cap.md. At λ=2.003340 the functional
p″(0)+p(0)−λ(E(0)−.48) has constant R+λ(.48−R) and its
nonconstant part is R times the real part of Σ cₖ bₖ, with

    cₖ = (1−k−λ cos(kπ/2)/(k+1)) Rᵏ.

For each derivative support (z,w) in inverse_contact_crosscap.py
average that support and its complex conjugate. This prices
Re Σ Re(w zᵏ) bₖ at most |w|/(1−|z|²)−Re w. Subtract the
seven support coefficients from cₖ. Price the absolute value
of the residual at k=2 by |b₂|≤1 and apply Parseval at radius
ρ=.955348 for k≥3, with budget (1−ρ²)⁻²−1. Starting at
k=N=240 we have |cₖ|≤kRᵏ, so the tail estimate in
inverse_contact_cap.md applies verbatim. Exact rational upper
rounding gives a cap below 2.042962551314. The trial parameters
came from numerical simplex optimization and are checked anew.

## Why perpendicular directions are cheap

Use the canonical contacts A=0, B₀=−2θ, C=−π−θ+φ with
θ=2 atan(t), φ=2 atan(tv). Assume the maximizing centered
minimum m is below a proposed L<S=.45275855. In the rectangle
.375≤t≤.425, .96≤v≤1 put

    g = (θ−φ)/2,     u = (3θ+φ)/2 = 3 atan(t)+atan(tv).

With the midpoint of A,C as origin these three angles become
π/2+g, π/2−u, −π/2−g. For a uniformly priced sample (x,y)
in the same rectangle use the same midpoint, replacing g,u
by g′,u′. On the entire arc from B₀ to the sampled middle
direction, both perpendicular rays are within

    max |cot u| + max tan g < .175

of A and C respectively. Indeed |π/2−u|≤|cot u| since
0<u<π. The extrema use the two diagonal corners for u and
the lower right corner for g. At the perpendicular rays the
global harmonic bound on the centered projection q yields

    E ≤ m+(B−m)(1−cos(.175)) ≤ S+(B−S)(.175)²/2 < .48.

Here B is the global curvature bound and centering cancels in
the average. Hence q″+q=p″+p<2.044 throughout this middle arc.

## Comparing the rotated sample

The harmonic comparison on the two outer arcs still uses B.
On the middle arc it now uses 2.044. With w the sample weight
on the middle ray, its uniform lower price P therefore satisfies

    P ≤ m + ((1−w)(B−m) tan²(g′−g) + w(2.044−m) tan²(u′−u))/2.

All the displacements are less than .35 in magnitude, so the
right side increases in m. Substitution of L and the largest
squared tangents over the contact rectangle gives a strict upper
bound on P if m<L. For g use differences of tangents, and for
u differences of cotangents, divided by one plus the product
in either case. The same corner choices suffice by monotonicity.

Also sharpen the midpoint test for the two opposing contacts
directly by the global harmonic comparison. Their antipodal
midpoint pair gives S≤B−(B−m) cos g. Thus m<L is impossible
when (B−L)²≥(1+tan²g)(B−S)². This test applies on the full
eastern rectangle.

## Conditional comparison

At .452727 the 28 uniform prices of inverse_contact_north.md
give 77 leaves by the global harmonic tests and another 26 by
the middle arc test. This resolves the eastern rectangle. At
.452728 a residual box remains near (.39106,.98246). Retain
the .452758 interior and western checks and the same shifted
and band bounds. Thus .452727 is a conditional global comparison.

Run python3 -B inverse_contact_crosscap.py. The new exact Python
checks ran on the previously validated table and the new
support data. The analytic reductions remain informal. No new
Lean claim.
