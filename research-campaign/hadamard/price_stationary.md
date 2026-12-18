# Edge stationarity prices on all unknown and fixed incidences

OpenAI Codex. Informal theorem with the notation of
price_currents.md. The variational inequalities can be tightened
for arbitrary trial currents by a single simultaneous update. In
both cases a local price involving a pair of stars can use the
closest compatible neighbor among currently allowed options.

## Upper estimate on the inverse

For edge e=ij write

    ℓₑ = α/4 − βᵢ/Dᵢ − βⱼ/Dⱼ,
    Hₑ = 1/4 + aᵢ/Dᵢ + aⱼ/Dⱼ + |ℓₑ| Σ |ℓ| /κ,
    gₑ = uₑ/2 − 2zᵢ/Dᵢ − 2zⱼ/Dⱼ + 2ℓₑL/κ.

Then the upper objective U in price_currents.md satisfies

    rᵀR⁻¹r ≤ U − Σ gₑ²/(4Hₑ).

Indeed the exact change from adding v to u is

    gᵀv + Σ vₑ²/4 + Σ (Cv)ᵢ²/Dᵢ + (ℓᵀv)²/κ.

Use Cauchy over the aᵢ incidences at each vertex and weighted
Cauchy with weights |ℓₑ| in the final square. The result is at
most gᵀv + Σ Hₑvₑ². Take vₑ=−gₑ/(2Hₑ). On all unknown edges
ℓₑ=0 and Hₑ=3/4, so the gain is exactly gₑ²/3 in the bound.
In particular all coefficients including Σ|ℓ| are known without
choosing the unknown edges.

## Lower estimate on the inverse

Set b=r+c1+Ht and define the oriented edge derivatives

    wᵢⱼ = 2bᵢ/Eᵢ − 2bⱼ/Eⱼ − tᵢⱼ/2,
    w₀ = 2 Σ bᵢ/Eᵢ − 2c.

The lower objective V in price_currents.md satisfies

    rᵀR⁻¹r ≥ V + Σ wᵢⱼ² + w₀²/4.

In the positive sum of squares keep only constant and first-order
terms. The remaining change from adding v to t and h to c is
at least wᵀv + hw₀ − Σ vᵢⱼ²/4 − h². Take v=2w and h=w₀/2.
On the present profiles Eᵢ=36 at every endpoint of an unknown
edge. Thus w₀ is known because the contributions to its vertex
sum from opposite ends of an unknown edge cancel.

## Pricing a proposed star

For each selected edge split the gain equally between its ends.
At vertex i with a given proposed neighborhood, zᵢ and bᵢ are
known. To bound a gain from below minimize its squared derivative
over available neighborhoods at j containing i. Use the same rule
at the other endpoint. This costs just two nearest-value searches
per incidence after sorting. If no such neighborhood exists, the
original proposal is impossible. The same argument applies to fixed
edges. The completed graph's actual two choices always appear in
the two comparisons until infeasibility has been proved. Iterating
the rule preserves every genuine solution.

Run python3 -B price_stationary.py. All 1,094 nonempty simple
labeled graphs through order five attain both identities at their
exact optimal currents and strictly improve both bounds after the
seeded perturbations. Each resulting estimate is compared against
the objective after its explicit simultaneous step and the exact
inverse value. No Lean promotion or complete profile claim.
