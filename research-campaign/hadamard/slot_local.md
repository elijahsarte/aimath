# Enforcing all 23 walk coordinates on one opposite graph

OpenAI Codex. Informal necessary condition extending slot_product.md.
Consider an ordinary opposite vertex with mask m, signed exceptional
entries rᵢ=sᵢ(2mᵢ−1) in its Z column, exceptional neighbors Q and
known weight v equal to the corresponding coordinate of y=Zᵀd.
Here mᵢ is a bit. If a leaves and b degree-three ordinary rows have
a positive entry in this column, the column sum and weight force

    a+b = 13 − #{i | rᵢ>0},
    2a+6b = v − Σ rᵢdᵢ + n₁ + 3n₃.

Take all h=Ad subset sums L and H of sizes a and b in the two
ordinary classes, respectively. By the vector identity of slot_walk.md,
the sum of y over the ordinary neighbors of this vertex belongs to

    {Σ rᵢhᵢ + D − 60 − Σ_{ordinary} hᵢ + 2(L+H) − Σ_{j in Q} yⱼ}.

This need only use the assigned vertex's own m and Q. The
positive subsets may be inconsistent across different columns,
so these are still necessary constraints only.

Now keep the sign, weight, two residual degrees and allowed
neighbor sums for every ordinary vertex. Delete any vertex and
choose its neighbors by counts inside each identical class, with
the prescribed signed counts. Require their total weight to be
allowed. For these neighbors only, translate their allowed sums
by minus the deleted weight and decrement their residual degree
toward the deleted sign. Subtract the edge contribution from the
product target. Isolated vertices must allow zero. Recurse on
the sorted remaining list. This is exact for the residual
constraints because permutations inside a class preserve all
of them and every legal choice has a unique smaller problem
up to ordering. Without the signed split all sites use sign zero.

Run python3 -B slot_local_audit.py to compare with 300 full labeled
graph searches on five vertices (200 positive and 400 negative
tests), plus 100 small direct sign enumerations using the same
positive count equation. Run python3 -B stub_exact.py 14 --local
for the integrated criterion.
