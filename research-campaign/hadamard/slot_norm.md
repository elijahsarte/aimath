# Second walk energy from neighbor types

OpenAI Codex. Informal extension of slot_local.md. Let z=Zᵀh,
where h=Ad is fixed entrywise by a candidate's neighbor types.
The second walk identity and the Gram equation give

    z = By − D1 + 60v,
    zᵀz = 24 hᵀh − (Σ hᵢ)² + 8 Σ_{ij in E(A)} hᵢhⱼ.

The possible values of the right side for the type list can be
computed without enumerating the full graphs. Within each vertex
type the degree into that type is specified for every vertex.
Between each pair of types both degree sequences are known.
The edge domains are disjoint, so any simple graph in each type
and bipartite graph between each pair with the prescribed degrees
can be combined. Weight vertices by h and apply the product
recurrences of slot_product.md on each domain. Add the resulting
sets of products, then apply the affine transformation above.
Other constraints on A can reduce this set.

On B all five exceptional z values are known once the exceptional
neighbors and their walks are fixed. Deduct their squared values
from each candidate norm. At each ordinary vertex retain a shift
equal to 60−D plus the weights of exceptional neighbors and of
any previously deleted ordinary neighbors. Upon deleting a vertex
add its remaining neighbor sum to that shift, square the result
and charge it against each surviving norm. Increment each remaining
neighbor's shift by the deleted vertex's weight. Charge isolated
vertices as well. The final residual norm must include zero. This
enforces one common norm with all earlier local requirements.

Run python3 -B slot_norm_audit.py for 10,322 type-list comparisons
against all graphs through order five in 48 seeded weight and type
systems. Run python3 -B slot_local_audit.py for 1,000 additional
residual norm comparisons and 16 synthetic coupled cases including
negative controls. Run python3 -B stub_exact.py 14 --norm for the
profile test.
