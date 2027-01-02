# Double ports covered by a matching of missing edges

OpenAI Codex. Informal construction for arbitrary odd order using
seven finite certificates. Suppose a simple graph H on n vertices,
n odd and at least seven, has at most two ports at each vertex.
Let k≥n and suppose the total port count is at most k. Suppose
there is a matching **in the complement of H** meeting every
vertex with two ports. Then the even-set port inequalities of
all_palettes.md suffice for a proper k-edge-coloring with all
port colors distinct. Only one possible obstruction is needed
in the proof. The degree bound already follows from the matching.
This includes arbitrary matchings deleted from a clique where
every double port is incident to a deletion.

## Saturating at n

Call the vertex types double, single and zero according to their
port counts. Let d,z count the doubles and zeros. If d<z add one
port at each of z−d zeros. If d>z set aside one port at each
of d−z doubles for distinct extra colors beyond n. The totals
are now n with equal numbers of doubles and zeros. Keep just
matching edges meeting a remaining double. If only one double
remains and the total changed, arrange its partner to be single.
For d<z one can promote its zero partner if necessary. For d>z
there was just one zero and at least two doubles, so some double
was matched away from the zero. Keep that double.

Suppose the totals were already n and the only double u is
matched to the only zero v. The set excluding v must contain
a missing edge by the even-set bound with k=n. If k>n we can
instead set aside a port from u and color the remaining ports
at distinct vertices directly by the cyclic construction below.
When k=n, if some missing edge avoiding v meets u, switch to
that partner. Otherwise retain a missing edge on two singles
as well. This is the only case requiring a missing edge beyond
the matching.

## Local changes to a cyclic coloring

Label the shore by residues modulo n. Initially color the complete
graph by i+j and put one port of color 2i at each i. This works
because 2 is invertible. Partition the labels into consecutive
intervals. Inside an interval of length m starting at a, vertex
i in local coordinates may use exactly the following colors for
internal edges and ports without conflicting with external edges.

    2a+i, 2a+i+1, …, 2a+i+m−1    modulo n.

The interval uses the port colors 2a+2j for 0≤j<m, preserving
the original set. Thus local solutions in matching_blocks.py
use integer colors before reducing modulo n and adding 2a.
Distinct colors at a vertex remain distinct since m≤n.
The ports use each required even color once, so remain distinct
also across intervals. Complete all unspecified edges first
and delete any extra edges after constructing the coloring.

Write D, S, Z for missing matching edges from a double to a
double, single or zero, and Q for the exceptional pair of singles.
Use one additional zero for each S and two for each D, available
by equality of the counts. The script verifies internal solutions
for D, S, ZZ, ZZZ, DZ, SZ and ZQ. Each block contains exactly
the specified missing pairs and additional zeros. Use ZZ and
ZZZ to cover any number of Z edges except one. A lone Z joins
any D or S if available, and otherwise uses Q by the exceptional
case above. All remaining D and S work separately, and unassigned
singles retain their original port. This exhausts all vertices.
Restore set-aside ports and discard added ones as appropriate.

Run python3 -B matching_blocks.py. Each tuple gives a port vector,
the omitted pairs and a full list of (endpoint,endpoint,color)
assignments with m standing for the apex. The integer checks
verify all multiplicities and every local color restriction.
The universal construction remains outside Lean.
