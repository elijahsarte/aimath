# Varying the tangent at each endpoint

OpenAI Codex. Informal refinement of price_lower.md after the
diagonal improvement in price_diagonal.md. For any trial vector v
define a centered tangent βᵢⱼ=vᵢ+vⱼ−dᵀv/m on unknown edges.
It has sum zero on every graph with the prescribed degrees. Keep
the notation δᵢⱼ of the earlier proof and let wᵢ=ceil(49152/Dᵢ).
Then the local price

    Σ_{j in Nᵢ} (4δᵢⱼβᵢⱼ−2βᵢⱼ²) − (wᵢ/3069)(Σ_{j in Nᵢ} βᵢⱼ)²

is valid with the same total budget 256 ‖e‖²−f(T,q). Indeed use
x²≥2βᵢⱼ x−βᵢⱼ² in the edge expansion. The sum-zero property kills
the common shift. The identical completion of squares gives the
stated penalty. This allows arbitrary v, including choices giving
negative local prices. Hence generate all masks before applying
the full minimum-sum budget test, with no single-price cutoff.

## Adaptive update

Start with v=q/2 rounded componentwise. Apply reciprocal propagation
and four pair-transfer sweeps as in price_diffuse.md. If the test
survives, choose at each site i a cheapest remaining neighbor set
Nᵢ after transfers. These choices may be inconsistent. Propose

    yᵢ=qᵢ−(wᵢ/12276) Σ_{j in Nᵢ} βᵢⱼ.

This takes the endpoint contribution suggested by differentiating
the total price in independent edge variables. Specifically, before
the centering constraint, stationarity with respect to βᵢⱼ would
require βᵢⱼ=δᵢⱼ−(wᵢΣᵢβ+wⱼΣⱼβ)/12276. Average y with two copies
of v and repeat for five trials, with fresh domains on every trial.
The integer update truncates quotients toward zero and clips scaled
coordinates to ±2³². No claim of optimality or convergence is needed.

Scale the local price by 3069 m² S². Both scaled edge contrasts
before squaring have magnitude below 2⁴⁰. Each new coordinate
update multiplies a sum of at most three of these by at most 4096,
so signed 64-bit arithmetic suffices. The original price has
magnitude below 2¹⁰⁰, and the transferred cost and budget bounds
from price_diffuse.md and price_lower.md still apply. Run python3
-B price_vector_audit.py for a direct rational least squares
comparison and python3 -B price_vector.py for the profile 14 replay.
No Lean claim.

The rational comparison verified 2,514 tangents, 1,478 with positive
price. One additional representative was excluded on profile 14,
removing the whole list 503. The 4,096 remaining representatives
span 2,322 lists and 31,028,811,156 recursive outputs. Use python3
-B price_vector_cross.py for the energy overlap.

List 503 passed energy, so the joint upper bound falls to 2,090.
