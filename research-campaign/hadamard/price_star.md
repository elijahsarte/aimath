# Pricing incident stars and the residual norm together

OpenAI Codex. Informal inequality for the profile 14 Gram upper
test. Keep the notation of price30.md and price_exchange.md.
Define λ by the maximum row sum of W+J, where J has all entries
one. This matrix is symmetric entrywise nonnegative. Thus

    0 < R ≤ W ≤ W+J ≤ λ I

in quadratic form order. For any integer trial z at scale S,
write e=m(Wz−Sr), score=mS² f(W,z/S), and δᵢⱼ=m(zᵢ−zⱼ).
In a realization f(R,z/S) is the squared inverse-R norm of
Rz/S−r. Consequently its contribution to m λ score is at least
the squared Euclidean norm of m(Rz−Sr). Since W−R is four
times the unknown graph Laplacian, a necessary condition is

    Σᵢ pᵢ(Nᵢ) ≤ m λ score,
    pᵢ(N) = 2 λ Σ_{j in N} δᵢⱼ² + (eᵢ−4 Σ_{j in N} δᵢⱼ)².

Here Nᵢ is a set of exactly dᵢ distinct positive-degree neighbors.
Summing the first terms counts each unknown edge twice and hence
accounts exactly for W−R. The second terms test the residual
without decoupling it from the actual neighbors at a site.

## Finite propagation

If the frontier witness from price_exchange.md already satisfies
this inequality, skip the test. Otherwise enumerate every possible
neighbor set at each vertex, including the empty set when dᵢ=0.
Remove a set if its price plus the sum of the cheapest remaining
prices at all other vertices exceeds the budget. If all remaining
sets at i contain j, require i at j. If none do, forbid i at j.
An empty domain certifies exclusion. Each deletion preserves any
realization because it must attain the budget and satisfy mutual
incidence. No inference of feasibility is made upon survival.

Use integer arithmetic. With the exchange bounds, |δ|≤2⁴²,
|e|<2⁵³, λ≤128. Each local cost is below 2¹⁰⁹, and the sum
over 23 sites fits signed 128 bits, as does m λ score.

Run python3 -B price_star_audit.py. For all 2,038 realizable
nonzero subcubic degree vectors through order six, the oracle
enumerates simple graphs and minimizes this exact combined price
for a seeded trial. The C++ propagation retains every case at
the minimum rounded up to integral score units and rejects 787
at one unit below. This is a necessary test only. No Lean claim.
Run python3 -B price_star.py for the profile 14 comparison.

The profile 14 replay retained 4,316 representatives on 2,454
lists corresponding to 31,543,891,578 recursive outputs. The two
additional lists 161 and 1220 both pass energy by python3 -B
price_star_cross.py, lowering the joint upper bound to 2,201.
