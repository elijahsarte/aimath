# Pricing all reciprocal decisions forced by a star

OpenAI Codex. Informal refinement under price_diffuse.md. After pair
transfers, fix a center i. For every j different from i, let mⱼ(b)
be the least remaining local price at j among options using the bit
b for adjacency to i. Discard a center option N when

    cᵢ(N) + Σ_{j≠i} mⱼ(1_{j in N}) > budget.

A missing class forces deletion directly. Every graph with star N
at i requires the indicated bit at every other vertex, proving this
necessary condition even after arbitrary earlier transfers.

For each j having both classes, transfer half the difference
mⱼ(1)−mⱼ(0) from j to i whenever the edge is used, truncating
toward zero and clipping at ±2⁹⁶. The resulting shift cancels
exactly on any graph. A full transfer without clipping would make
both margins equal at j and put their difference on the center.
This would turn the displayed bound into a sum of independent
minima after minimizing over N. Use four half-transfer sweeps
and one full-transfer sweep, alternating the center order. Refresh
the ordinary propagation after each sweep. Skip if the budget
exceeds four times the sum of minima after pair transfers.
A local option receives at most 5·2·22 additional shifts, keeping
its magnitude below 2¹⁰⁵ and even 23 such costs within 128 bits.
The missing-class sentinel is never added to a cost.

Run python3 -B price_block_audit.py for small arbitrary costs against
exhaustive graph minima, and python3 -B price_block.py for the
complete profile 14 replay. No Lean claim.

All 2,038 optimum small cases survived the audit. At a budget one
below optimum, simultaneous prices reject 64 more in addition to
1,840 pair-propagation exclusions. On profile 14 they exclude an
additional 25 representatives across 12 whole lists, leaving 4,097
representatives, 2,323 lists and 31,028,857,016 recursive outputs.
Use python3 -B price_block_cross.py to check the energy overlap.

The exact energy replay retained nine of these 12 new exclusions,
bringing the joint upper bound to 2,091 lists.
