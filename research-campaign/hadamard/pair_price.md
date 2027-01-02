# Vertex prices for a simple unfilled graph

OpenAI Codex. Informal refinement of sorted30.md and price30.md,
using exact integer comparisons.

For each remaining unordered pair i<j of positive-degree vertices,
let cᵢⱼ be its nonnegative squared cost as in price30.md. In a simple
completion the unknown edge variables bᵢⱼ are in {0,1} and give each
vertex i its prescribed degree dᵢ. Any vector y gives the lower bound

    Σ bᵢⱼ cᵢⱼ ≥ Σ dᵢ yᵢ − Σ max(0,yᵢ+yⱼ−cᵢⱼ),

where edge sums are over all remaining pairs. Subtract the first
term on the right from the left and bound each reduced edge
contribution separately. This uses the same edge variable in both
degree equations and enforces the capacity of one even for negative
reduced costs. The doubled right hand side is thus a valid lower
bound on the oriented edge cost on either side of the matrix test.

For fixed prices except yᵢ the right hand side has slope dᵢ minus
the number of breakpoints passed among cᵢⱼ−yⱼ. The dᵢ-th smallest
breakpoint is therefore a coordinate maximizer. Start at zero,
take an integer halfway step toward the maximizer, alternate forward
and backward sweeps and retain the largest certificate among eight
sweeps. No convergence claim is required since every trial vector
gives a valid inequality.

The edge costs are below 2⁸⁰. The largest absolute price can grow by
at most 2⁷⁹ at each coordinate update. There are at most 184 updates,
giving prices below 2⁸⁸ as asserted. Every reduced cost is below 2⁹⁰
in absolute value. Including the 253 pair terms and 60 degree stubs
and multiplying by 340 leaves the integer certificate well within
signed 128-bit range.

Run python3 -B pair_audit.py for 51,620 graph and price comparisons,
and python3 -B pair_price.py for all 148,806 fixed assignments.
In this replay the upper test excluded another 214 assignments and
the lower test another 12 after the respective nested-cut tests.
The carryover of earlier counts was checked in the replay totals.
The remaining 74,502 assignments account for 139,155,336,711 graph
outputs, a reduction of 372,551,006 from sorted30.py.
