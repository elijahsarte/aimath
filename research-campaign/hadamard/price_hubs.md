# Exact spectral thresholds from the two degree-four stars

OpenAI Codex. In the setting of price_spectral.md the bounds improve
to T > 9.641 I for profile 9 and T > 9.644 I for profile 14. Both
persist under further conditioning by monotonicity. These are optimal
to three decimals for the relaxation allowing every star pattern
regardless of whether the residual graph is realizable.

Let e indicate adjacency of the two degree-four vertices. For each
ordinary degree a count vertices touching only the first hub, only
the second and both. The remaining vertices of this degree touch
neither. Each hub needs 4−e ordinary neighbors. The script enumerates
all such triples subject to degree and capacity, identifying swaps
of the hubs. The ordinary residual demand vector d has half sum
m=22+e. Write B for the two ordinary neighbor columns.

Subtract λI. Before subtracting J the ordinary block is
N=D+4ddᵀ/m with D=diag(24−λ−4d). Since D is positive, form
P=UᵀN⁻¹U for U=[1,B] by the rank-one inverse identity

    P = UᵀD⁻¹U − uuᵀ/(m/4 + dᵀD⁻¹d),   u=UᵀD⁻¹d.

Then S=1−P₀₀>0 is necessary and sufficient for N−J positive
definite. Eliminate the ordinary block by completing the square
first for N and then for the negative rank-one term. The remaining
two-dimensional matrix is

    (24−λ)I + 4e [[0,1],[1,0]] − 16P₁:₂,₁:₂ − vvᵀ/S,
    vᵢ=1−4P₀ᵢ for i=1,2.

This matrix must have positive first diagonal and determinant.
In price_hubs.py the stored P and S are multiplied by L and
the final matrix by 1000 L² S (using unscaled S). All tests use
integer arithmetic. Run python3 -B price_hubs.py. The 315 and
195 patterns pass at the stated thresholds. At one thousandth
higher both fail with e=0 and one private leaf per hub. The
three common neighbors have degrees 2,2,2 and 2,2,3 respectively.
These failures concern the conditioned lower matrix alone.
