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
