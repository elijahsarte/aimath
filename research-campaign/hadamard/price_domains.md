# Restricting neighbor sets after edge conditioning

OpenAI Codex. Informal deduction under the same 30-edge assumptions
as price_condition.md. Run the conditioned edge tests and force
all incident edges at one tight vertex at a time. Whenever testing
all remaining pairs leaves no tight vertex, retain the final graph
of allowed edges. At this stage each original vertex of positive
remaining degree still has original degree three. Moreover no two
of these vertices are joined in the fixed part. This holds initially
and survives each update because the newly fixed edges all touch
one vertex whose demand becomes zero.

Consequently the improved diagonal inequality of price_diagonal.md
still applies with the current fixed graph. Recompute the lower
trial, and generate only neighbor masks supported by allowed edges.
For every selected tangent run the lower dual test, pair transfers
and full-center transfers on these restricted domains. Every genuine
completion still supplies a mask at each active site and obeys all
the price constraints. The method never restricts the graph merely
because a single trial witness avoided an edge.

Run python3 -B price_domains.py. The program specializes the earlier
C++ tests in memory, preserving the original conditional edge
certificate and the reciprocal propagation checks. No Lean claim.

Before repricing, price_factor.hpp checks existence of a simple
realization on the allowed support. Pick a remaining vertex with
fewest possible complete neighbor sets. Try every such set, zero
that vertex and decrement each chosen neighbor. At this step no
edge between two remaining positive-degree vertices has been
selected. Thus the allowed support among them is unchanged and a
failed state can be memoized by the remaining degree vector alone.
A successful terminal state is a realization. Failure excludes
all possible choices at the selected vertex.

Run python3 -B price_factor_audit.py. Enumerating every allowed
support through five vertices and every even-sum degree vector
bounded by three and by local support size yields 48,146 yes and
89,398 no cases, all matching direct subgraph enumeration.

## Replay compilation

The nested generators now return their intermediate source paths
and compile only the final translation unit. Their public compile
functions still perform a complete compilation of each requested
test, with warnings as errors. No intermediate shared library
contributed to the final executable. The generated main C++ files
from diagonal through conditioning were compared byte for byte
with the prior generators, and the domain translation unit was
compared with its running replay. Run python3 -B price_sources.py
to check the six recorded SHA-256 hashes. These cover generated
main files only, not included headers.

The support test excludes two representatives and restricted star
pricing excludes 23 more. The 3,908 survivors span 2,199 lists
and 30,579,254,399 recursive outputs. Run python3 -B
price_domains_cross.py for the energy overlap.

The energy replay passes all newly eliminated lists except 29
and 1613. Thus 15 additional lists are excluded jointly, leaving
the upper bound 1,980.
