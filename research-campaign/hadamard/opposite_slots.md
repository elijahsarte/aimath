# Simultaneous opposite neighbor sets from the five ordinary masks

OpenAI Codex. Informal extension of [stub_exact.md](stub_exact.md).
For each surviving assignment D recover q and then p=q−S. Use the
same forward fill as supplied the p domains. At exceptional column j
there are hⱼ remaining ordinary neighbors, and on each signed row i
either pᵢⱼ of these have bit i set when tⱼ is positive or hⱼ−pᵢⱼ
when tⱼ is negative. For each distinct forward mask M let n(M)
count the ordinary vertices having that mask. Recursively enumerate

    0 ≤ xⱼ(M) ≤ n(M),     Σ_M xⱼ(M) = hⱼ

with those five prescribed bit sums. The recursion only prunes when
a remaining bit sum cannot fit in the remaining cardinality. This
enumeration is over mask multiplicities. It chooses no permutation
of vertices within a common mask.

Each ordinary vertex with mask M has degree d=2|M|−3. Without an
isolated exceptional row, require Σⱼ xⱼ(M) ≤ n(M)d. In profile 14
there is one such isolated row i with sᵢ=1, so split by its sign.
The positive sign on an ordinary column means M contains i. As
in isolated_corner.md an ordinary vertex has exactly (d+1)/2
positive neighbors and (d−1)/2 negative neighbors. Hence for each
sign ε require

    Σ_{j : Xᵢⱼ=ε} xⱼ(M) ≤ n(M)(d+ε)/2.

The isolated relation at the exceptional columns themselves is
already enforced by the row i of q=p+S. These tests ensure the p
neighbors can be chosen simultaneously. Indeed apply the cyclic
run construction in [balanced_slots.md](balanced_slots.md) to each
class and sign. Run python3 -B opposite_slots_audit.py for the
direct labeled oracle on 800 small capacity tests, 217 passing.

For the strengthened test use balanced_slots.py to require the
remaining simple graph with these signed degrees as well. The
within-sign tests and the opposite-side bipartite comparison are
applied at the same class totals. This constructs only a graph
consistent with these requirements. It need not have the required
Gram determinant or admit the required sign matrix.

Run python3 -B stub_exact.py 14 --slots for the signed capacity
comparison. The complete run leaves 3,441 of 3,871 lists, unchanged
from the individual assignment comparison. The distinct flag
--complete adds the residual graphicality requirements.
