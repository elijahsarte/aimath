# Counting the opposite graphs forced by an isolated row

OpenAI Codex. Informal derivation with exact integer checks.
Use the signed degree split in isolated_corner.md at profile 14.
Keep as a marked type the opposite exceptional labels and degrees,
the exceptional induced graph, the signs from the isolated row
there and the multiset of (degree, sign) on ordinary vertices.
This forgets the remaining prescribed signs and their realization.

For each type the three independent graph problems count labeled
completions exactly. Process the exceptional vertices first
as in isolated_corner.md, but enumerate every subset of neighbors
with positive residual degrees. Group remaining eligible vertices
by equal demand a. Choosing k of n such vertices multiplies
the continuation count by the binomial coefficient (n choose k)
and decreases k of their demands to a−1. The recursion remembers
only the sorted nonzero demands split by eligibility. Check the
terminal sums separately on each side in the bipartite problem.
Run python3 -B isolated_count_audit.py to compare the recursion
with all direct labeled counts on 52,625 small degree tuples.

Before quotienting the exceptional coordinates, isolated_count.py
counts 753 marked types with 222 graphical and 2,730,256,062,959,026,800
labeled completions, summing over types. The positions of the
ordinary degree-sign classes are fixed. Passing to a single
representative under permutation of identical exceptional labels
and degrees gives 132 types, 38 graphical. The signed adjacency
tests of isolated_filter.py leave just 32 marked types with
717,770,571,065,351,280 labeled completions. Run python3 -B
isolated_orbits.py for these counts.

For each marked type divide its labeled count by the order of
the group preserving the marking. This group is the product of
permutations within ordinary degree-sign classes with the
automorphisms of the exceptional induced graph preserving
degree, label and sign. The sum of these quotients after filtering
is 42902638898015/1536. It is only a lower bound for the number
of isomorphism classes under the markings, since it assumes
every stabilizer has order one. Distinct markings may describe
the same underlying unmarked graph.

## Exact orbit sizes by averaging fixed counts

To obtain the orbit count average the number of labeled
completions fixed by each group permutation. Evaluate the
ordinary permutations by partitioning each class of size n into
cycles, counting the permutations of a given shape by dividing
n! by the product of a^h h! over cycle lengths a of multiplicity h.
Visit each exceptional automorphism directly.

A pair of vertex cycles of lengths a and b has gcd(a,b) edge
orbits under simultaneous rotation, each of length lcm(a,b).
Including j such orbits adds j b/gcd(a,b) to each vertex of
the first cycle and j a/gcd(a,b) to each of the second. Within
a single cycle of length a each distance contributes degree two
except the possible antipodal distance, which contributes one.
Forbid all edges internal to exceptional vertices and all edges
outside the current subproblem. Pick a cycle, fill its remaining
degree using the indicated choices, multiply by the independent
binomial counts and recurse on the other cycles. Zero residual
degrees can be dropped. The three independent fixed counts
multiply before averaging over the common permutations.

Run python3 -B isolated_burnside.py. Check separately the sum of
the permutation multiplicities, integer division in the average
and agreement of the identity term with the labeled recursion.

The exact result is 44,432,755,231 marked graph classes for the
32 retained types, substantially higher than the estimate one
would obtain by ignoring stabilizers. This is a count for the
signed degree relaxation, not an enumeration of sign matrices.
A direct replay through all these classes would remain expensive.
