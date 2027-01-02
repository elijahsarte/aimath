# Repeated cut endpoints on a seven-vertex shore

OpenAI Codex. Exact finite extension of eight_ports.md.
Let G be a simple graph on seven vertices. At each vertex i
prescribe pᵢ external edges, called ports, with Σpᵢ≤5 and
deg(i)+pᵢ≤5. A five-coloring with pairwise distinct port colors
exists exactly when e(G)≤15 and every even vertex subset S obeys

    e(S)+Σ_{i∈S}pᵢ ≤ 5|S|/2.

Necessity follows by joining all ports to a common eighth
vertex and applying the matching bound to each odd set.
For sufficiency seven_ports.py constructs all simple graphs
up to isomorphism by adding a vertex with every possible
neighborhood to representatives at the preceding order. A
key is the minimum adjacency bit mask over all orderings by
degree, varying permutations within each degree. Equal keys
imply isomorphism. This yields 1044 representatives at seven.
Odd sets inside G of size at most five satisfy the bound by
simplicity. The only nontrivial even subsets for the port
test have sizes two, four and six.

For each eligible representative enumerate all port counts
within the vertex capacities and total limit. Reject a tuple
if an even-set test fails. If the sum is below five and a
coordinate can still increase, defer it to an extension. All
maximal tuples have total five, also implied by apex_fill.md.
For each of 167270 maximal tuples assign ports consecutive
disjoint colors in vertex order. Construct a coloring of all
internal edges and verify every edge and vertex conflict by
a second pass. Thus two seven-vertex shores with at most five
cut edges admit distinct cut colors exactly when both pass,
by aligning colors with one permutation. This covers arbitrary
multiplicities of the attachment vertices. The assertions are
finite Python evidence with informal coverage proof.

ApexFill.lean passed the pinned warning and axiom check for
four scalar implications in the general saturation argument.
The graph reduction and enumeration remain outside Lean.
