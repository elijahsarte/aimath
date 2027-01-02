# Six edges between two seven-vertex shores

OpenAI Codex. Extend port_patterns.md to balanced cuts of size
six. In a simple graph on fourteen vertices of maximum degree
at most five, if such a cut exists, the odd-set inequalities are
necessary and sufficient for a proper five-edge-coloring.

Each shore has at most fourteen edges because twice its internal
edge count plus six is at most 35. A cut coloring must repeat
at least one color. Of the 203 partitions of six labeled ends,
all but the discrete partition are available for the search.
Use the independently checked local coloring search of
port_patterns.cpp, splitting the 202 partitions into batches of
at most 52. For every seven-vertex representative and every
multiset of endpoints within the degree cap, keep three data.

* Record accepted color partitions in a bit mask.
* Mark the pairs of ends that coincide at a vertex.
* For each vertex subset record its size parity, the mask of
  its incident cut edges and its slack as in port_patterns.md.
  Keep the minimum slack per parity and mask, and omit slack
  at least the number of marked ends. These larger slacks can
  never participate in a strict odd-set violation.

There are 257749 assignments giving 20195 distinct signatures.
Index the second shore by signature, with one bit per signature.
For each possible color partition, coincident pair, or slack
triple, store the set of indices possessing that feature.

For the first shore start with all signatures and close under
the five adjacent transpositions. Because these generate every
permutation, this includes every bijection of ends. Renaming
a partition also relabels its blocks by first appearance. The
permutation of partition bits is implemented by grouping all
bits with equal displacement and shifting each group together.

For each of the 1247587 resulting signatures exclude every
second index sharing a color partition or a coincident pair.
The former admits a coloring by permuting one palette, and
the latter would give parallel edges. The remaining 6598722
comparisons all have an odd-set witness. For each first-shore
triple with mask m and slack h take the union of second indices
possessing an opposite parity triple with mask n and slack b
such that the population of m AND n exceeds h+b. These are
exactly witnesses by counting the internal cut edges of the
union. The program checks that these unions exhaust all indices
remaining in each comparison.

Run python3 -B six_compare.py. The exact Python and C++ checks
use the same local coloring verification as the smaller cuts.
The graph proof and finite enumeration are outside Lean.
