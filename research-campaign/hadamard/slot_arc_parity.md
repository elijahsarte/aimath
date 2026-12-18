# One parity system on both orientations and their adjacency sums

OpenAI Codex. Informal structural reduction using slot_arc_walk.md.
For each ordinary site append its six attributes to a leading 1.
Write U for these row vectors and let V be the corresponding rows
of neighbor sums, including the residual degree at the front. Once
a sign option at a site is chosen its V row is known. In any
completion V=GU for the ordinary adjacency matrix G. Hence UᵀV
is symmetric with even diagonal because G is symmetric and has
zero diagonal. These hold on both axes with independent G.

Work over the field of two elements. Put one bit per upper
triangular entry on each axis. At site i encode UᵢⱼVᵢₖ+UᵢₖVᵢⱼ for
j<k and UᵢⱼVᵢⱼ for j=k. The sum of the chosen words must be zero.
Include one further common block of bits indexed by all ordinary
row-column intersections, using bit 1 for a positive sign. Each
option contributes its own sign bits at those coordinates, zero
everywhere else. This block too must sum to zero, by agreement
of the two descriptions.

Fix a candidate at one site. For each other site choose a reference
word and take the differences of the remaining words from it.
The candidate plus the sum of the other references must lie in
the linear span of all these differences. A completion gives such
a representation by selecting one difference per other site. The
test relaxes those choices to arbitrary linear combinations. Delete
unsupported candidates and repeat together with reciprocal edge
propagation.

For strictness take six one-hot tails of length four, two groups
of three sites with attributes 0 and 1 respectively. Each site
needs one neighbor in its own group and adjacency means intersection
one. Allow any column with zero ordinary neighbors. Each site can
choose either partner of its group so reciprocal propagation alone
retains candidates. The diagonal parity for the group attribute
would need three to be even. This is an abstract example.

Run python3 -B slot_arc_parity_audit.py for exact comparison with
direct affine enumeration on 500 systems, 300 random graph and
bit assignments, and the strict example. Run python3 -B
stub_exact.py 14 --arc-parity --signed for the combined filter.
