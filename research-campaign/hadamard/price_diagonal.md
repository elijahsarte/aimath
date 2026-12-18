# Stronger coordinate bounds for known incident edges

OpenAI Codex. Informal improvement of the tangent in price_lower.md.
Keep the two profiles 9 and 14 at 30 edges, with original degrees
a, residual degrees d and fixed edge set F. Let A consist of vertices
with dᵢ>0. Every member has original degree three and there are no
fixed edges within A. Each inactive j has ℓⱼ fixed active neighbors
and bⱼ fixed inactive neighbors. Define

    Dᵢ = 24 − 4dᵢ − Σ_{j fixed adjacent to i} 8ℓⱼ/(11−2bⱼ)

for i in A. Each term in the sum is at most four because ℓⱼ+bⱼ≤4.
Hence Dᵢ≥12.

Write h=u+c1 with u perpendicular to 1. Expand the conditioned matrix
directly, keeping the known adjacency quadratic form,

    hᵀTh = Σ (24−4dᵢ)uᵢ² + 8 Σ_F uᵢuⱼ + 4(dᵀu)²/m
           + 8c aᵀu + 263 c².

Drop the nonnegative centered-degree square. For each fixed edge
inside the inactive set charge four times the squared value at
each endpoint. For a fixed edge from active i to inactive j charge
8ℓⱼ/(11−2bⱼ) times uᵢ² and 2(11−2bⱼ)/ℓⱼ times uⱼ². The coefficients
multiply to 16, so this covers the worst negative cross term.
At every inactive coordinate at least two units remain because
4bⱼ+2(11−2bⱼ)=22, with the second term absent if ℓⱼ=0. Completing
the square in c loses at most 16(aᵀu)²/263. Since aᵀu=(a−3·1)ᵀu
is supported on the inactive coordinates in this expression, the
two retained units suffice by 8 Σ(aᵢ−3)²≤263. Thus

    hᵀTh ≥ Σ_{i in A} Dᵢuᵢ².

The argument of price_lower.md now replaces 4096 in the scaled
price at i by ceil(49152/Dᵢ). The ceiling rounds the price downward
because the penalty is subtracted. This new integer is at most
4096, so the earlier nonnegativity and intermediate size bounds
remain valid. In price_diagonal.hpp the common denominator 3465
works since 11−2bⱼ belongs to {5,7,9,11} on each active incidence.

Run python3 -B price_diagonal.py for profile 14. This strengthens
the lower price independently of simultaneous budget propagation.
Only proposals involve floating point. No Lean claim.

python3 -B price_diagonal_audit.py confirmed all ten endpoint splits
and 66 active budgets by rational arithmetic. Only the degree-three
residual case keeps the old coefficient. The complete profile 14
replay in price_diffuse.py passed with 10 new representative exclusions
at the diagonal step. The resulting 4,274 representatives span 2,423
lists and 31,531,300,699 recursive outputs.
