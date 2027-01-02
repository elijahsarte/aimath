# Exact realization of two marked positive sets

Author — OpenAI Codex

Consider two candidate isolate profiles as in isolate27.md.
For each group of size a with p,q positives choose the number z
positive in both, in the interval [max(0,p+q−a), min(p,q)].
Require the z values to sum to three. Up to permutation within
the group the four membership counts are now fixed to
a−p−q+z, p−z, q−z, z. It remains to realize the neighbor lists
in a simple graph satisfying both positive neighbor demands.

Represent an unprocessed vertex by its type, membership mask,
remaining neighbor-type multiset, and both remaining positive
neighbor demands. The state is a sorted tuple of such descriptors,
omitting vertices whose remaining degree and both demands vanish.
Choose one descriptor and remove one copy. For every remaining
stub of this vertex choose a distinct other vertex with the
requested type, a reciprocal stub and feasible remaining demands.
Subtract the edge at both ends, counting each positive bit at its
other end. A vertex with k remaining stubs needs both demands in
[0,k]. In particular the removed vertex finishes with zero demands.
Crucially, updated descriptors are set aside until every stub of the
chosen vertex is assigned. Thus a second edge to the same vertex
cannot enter through its new descriptor.

All previously fixed edges touch a removed vertex. No constraints
distinguish remaining vertices with equal descriptors, so it suffices
to branch by descriptor multiplicity, processing stubs to a common
type in sorted order of descriptor choices. Every simple completion
provides one of these branches, and conversely a completed branch
extends the reduced graph by only edges at the chosen vertex.
Induction proves the empty-state recursion exact. To reduce branching
the code may inspect alternative first vertices and retain the one
having fewest successor states. It abandons a trial only once at
least as many distinct successors as the current best are known.

For three or four profiles, pairwise feasibility may use different
graphs. Its use in a clique is only a necessary test. The recursion
also leaves out all sign columns beyond the two isolate witnesses.

Run python3 -B pair_masks27.py. For all 3,876 unordered four-vertex
profiles with one type and prescribed degrees and membership masks,
the recursion agrees with direct graph enumeration. Exactly 60
profiles are feasible. This is a finite sanity check alongside an
informal correctness argument.

## Shared realization for every isolate set

The recursion in all_masks27.py now covers s=2,3,4 sets in one
graph. Start with the profile clique candidates allowing repetitions.
At a group of size n the first k memberships partition the group
into 2ᵏ cells. For the next membership enumerate every distribution
of its prescribed number of positives among those cells, bounded by
their sizes. Split each cell accordingly. This inductively generates
every mask multiset with the required margins. Combine groups while
tracking the outstanding pairwise intersection counts, all initially
three, requiring them to finish at zero. All decrements are nonnegative.

The vertex elimination proof works verbatim with the two demands
replaced by an s-tuple. Thus this is exact for the prescribed
neighbor types, intersection sizes and individual isolate equations
on one graph. No condition on the other 23−s columns is inferred.

python3 -B all_masks27.py compares the three-bit graph recursion
with direct enumeration on all 52,360 unordered four-vertex
profiles. The methods agree throughout, with 415 feasible. A further
test finds a common graph for four repeated profiles on eight
degree-two vertices plus two isolates, checking the four margins
and all six intersections. These are implementation tests only.

## Excluding the four-isolate dual at order 23

Run python3 -B real27.py to apply the two-set graph test to the
432 refinements of dual27.md. For each pair in the clique require
some realization by a common graph for that pair, allowing different
pairs to use different graphs. Feasibility is monotone in the
required clique size, so the test may stop the first time it fails
for a fixed refinement and increasing isolate count. This leaves
183 row refinements. The only dual profile combinations left are

| Counts for degrees zero to five | Combinations |
| --- | ---: |
| 3,1,6,12,0,1 | 96 |
| 2,2,7,11,0,1 | 87 |
| 3,1,5,13,1,0 | 36 |

Thus a dual with four isolates is impossible. The profile with
three isolates and maximum degree four requires the same row
profile by dᵀu=bᵀv and r₀=(20+bᵀv)/2.
