# Neighbor attributes in both orientations

OpenAI Codex. Informal refinement of slot_arc_pair.md. For each
candidate sign row, retain the two sets of possible and required
neighbors found by the pair test. Every ordinary A neighbor carries
a six-vector consisting of the degree-three bit and the five
exceptional-column mask bits. Require a set of the prescribed size
between these bounds with vector sum equal to the demands of
slot_bridge.md.

The B condition can be derived in the same assignment. At an
ordinary B column j the candidate column of Z is known. Write Q
for the known exceptional neighbors of j, n for the number of
ordinary neighbors and D=uᵀd. Each potential ordinary neighbor
k has weight yₖ and five bits corresponding to signs sᵢZᵢₖ. The
required total weight of the ordinary neighbors is

    (Zᵀh)ⱼ + D − 60 − Σ_{k∈Q} yₖ,

by slot_walk.md. Each exceptional A row i already has its entire
neighbor set fixed by the joint row assignment. Thus the number
of set bits at i among ordinary neighbors of j is

    (n + 1 + sᵢ(AZ)ᵢⱼ − Σ_{k∈Q} Xᵢₖ) / 2.

Indeed (AZ−ZB)ᵢⱼ=−sᵢ and multiplication by sᵢ converts the
ordinary part of ZB into twice the bit count minus n. Impose all
six margins by choosing n neighbors at once. In either orientation
subtract the required neighbors, enumerate subsets of the possible
nonrequired neighbors, and collect their vector sums. The actual
neighborhood of any completion must occur in this enumeration.
Repeat both tests to a fixed point. This is still local support
and different sites may use inconsistent partners.

Run python3 -B slot_arc_walk_audit.py for 500 masked subset
comparisons, 500 direct signed count tests and two propagation
controls. Run python3 -B stub_exact.py 14 --arc-walk --signed
for the integrated search.
