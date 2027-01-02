# An early energy and walk balance from grouped incidences

OpenAI Codex. Informal pruning criterion. At ordinary opposite
vertices ℓ put aℓ=1+3bℓ and yℓ=aℓ+4(Bt)ℓ. For each exceptional
vertex j let rⱼ count ordinary neighbors and Mⱼ,Vⱼ be their
sums of a and y. Then

    Σ_{ordinary} yℓ² = Σ_{ordinary} aℓ² + 4 Σⱼ tⱼ (Mⱼ+Vⱼ).

This follows by factoring yℓ²−aℓ² and interchanging summations.
The Vⱼ already have finite candidate sets from slot_walk.md.
Even before choosing individual ordinary masks Mⱼ is fixed.

Indeed let Dᵢⱼ count ordinary A neighbors of exceptional row i
with bit j in the signed transpose mask, and let eᵢ be that row's
ordinary degree. The grouped column of W contains sums of Dᵢⱼ by
type. The signed adjacency shift S from corner_transfer.py gives

    Pⱼ = Σᵢ (sᵢDᵢⱼ + [sᵢ<0]eᵢ − Sᵢⱼ).

For positive tⱼ this counts all set bits of ordinary B neighbor
masks of j. For negative tⱼ the set bit count is 5rⱼ−Pⱼ.
Call this count Fⱼ. The ordinary degree sum is 2Fⱼ−3rⱼ, giving
Mⱼ=rⱼ+3(2Fⱼ−3rⱼ).

The excess (Vⱼ−Mⱼ)/4−tⱼrⱼ is the signed number of incidences
to other exceptional vertices among j's ordinary neighbors.
For each sign the incidence count is bounded by the total
remaining degree 2Fⱼ−4rⱼ and by the sum of min(rⱼ,rₖ) over
other exceptional vertices k of that sign. Apply these bounds
and integrality, then convolve the five candidate sets of tⱼVⱼ
and require the target from the factored identity.

Run python3 -B slot_balance_audit.py for 1,000 labeled cases with
independent degree sums and positive and negative energy tests.
Run python3 -B stub_exact.py 14 --balance for the walk filter with
early pruning. Add --balance to any stronger walk option to apply
the same pruning. The original paths remain available.
