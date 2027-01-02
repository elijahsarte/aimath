# Widths on the two sides of the shortest paths

OpenAI Codex. Informal theorem. At a root r of eccentricity at most
three, for each distance-three site x form the bipartite graph whose
edges are the internal pairs of shortest paths from x to r. Let k,d
be the sizes of its two shores, counting only nonisolated vertices,
in order from x to r. If

    k ≥ 2,  d ≥ 2,  k+d ≥ 6,

then 2n suffices for this prism root provided n suffices on G. This
requires neither a size-three matching nor degree bounds on individual
gateways. For example take two cliques each with a tip attached to
the entire clique. Join their shores by two disjoint stars centered
on opposite sides, covering both shores. With at least three vertices
in each clique, the tips are the only distance-three pair and the
cross matching number is just two. With sizes two and four the same
criterion still applies in both directions. The assertion about the
prism is conditional on base sufficiency.

## Argument

Follow three_paths.md. There is more than one shortest path from
each far site, so the adaptive bound applies for h≥6. With h=1
the two far pairs can always choose paths with disjoint interiors.
Indeed the first bipartite graph contains two disjoint edges, since
a pairwise intersecting family of bipartite edges is a star. If every
edge of the second meets both, it uses only the same two vertices
of each shore, contrary to the sum requirement. With h=2 at most
one interior vertex is missing, so some path is occupied. Pairs
nearer to the root are handled as in three_paths.md.

For h=3,4,5 keep the same notation. Among h+1 pairs, j near pairs
claim distinct empty exits, b exits are empty, H=h−1−b other
nonroot holes remain, and F=h+1−j pairs are far. Assume no delivery
of price at most h+2. Each gateway offering an occupied exit to
a far pair must be empty, and no other pair can use that gateway
or five suffice. Thus at most H rows have d>b. In particular b≥2
since F>H. A live exit is one accessible from the row by an occupied
gateway. Such exits are unclaimed and empty.

* At h=3 all rows have d=2 and k≥4. Use the parity and target-layer
  argument of unbalanced.md without change.
* At h=4 and b=2, all but at most one row have d=2 and k≥4, hence
  have two distinct occupied gateways at the same exit. There are
  at least F−1=4−j such rows and only 2−j unclaimed exits, so two
  can deliver there for six. At b=3 all gateways are occupied.
  Each row of width d=2 again has a doubled exit. If every row is
  such, two share a doubled exit. If some row has d=3, it reaches
  every empty exit and rules out a doubled exit on any other row.
  Thus all have d=3, j=0, and all must offer each exit by the same
  unique gateway across rows to avoid cost six. These three gateways
  must be distinct since k≥3. This is precisely the mixed-layer
  exception resolved in three_paths.md.
* At h=5 each unclaimed exit can accept at most two live offers
  from different rows or seven suffice. If b=4 every row has at
  least two live exits, exceeding this total capacity. At b=3 each
  row has at least one live exit since H=1. Thus F≤2(3−j), forcing
  j=0 and every row offering just one live exit. At most one row
  can have d>3, so some row has k≥3, giving two occupied choices
  for its sole live exit. Another row offers that exit and six
  suffice. Finally at b=2, H=2. A row without live exits would use
  both vacant gateways and have d≥4, so at least one of these
  gateways reaches an occupied exit. It cannot be used by another
  row. Thus at most one row lacks a live exit. But F−1>2(2−j).

This proves the criterion. path_width.py checks small path graphs
and the scalar pigeonhole bounds only. The graph theorem is informal.
