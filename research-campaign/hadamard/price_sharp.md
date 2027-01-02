# The only obstruction to a four-edge frontier

OpenAI Codex. Informal proof with a finite Python check. Retain
the sorted coordinates and the minimum squared-cost realization
with ties resolved by minimum total index length from price_cut.md.
Delete isolated sites before setting indices. Every five-edge cut
splits a consecutive connected component of six sites in half.
Up to reversal, its degrees in order are 333133. In particular if
all positive degrees are at least two, width four suffices.

## Rewiring criterion

Remove several crossing edges and reconnect exactly the same
incidences by simple edges, avoiding occupied pairs. Suppose that
fewer edges now cross, at most one, and any new crossing interval
is contained in an old removed interval. Then squared cost cannot
increase and total index length strictly decreases.

Indeed for gaps gᵢ=qᵢ₊₁−qᵢ≥0, each removed or added edge
contributes gᵢgⱼ for each ordered pair of gaps in its interval.
If both gaps are strictly on the left, every added edge covering
both charges a distinct old incidence at its left endpoint, which
necessarily covered both gaps before. Use right endpoints for two
right gaps. Every other pair requires crossing the cut itself, so
the containment condition suffices. For i=j the intervals covering
a gap never increase in number and those covering the middle gap
strictly decrease, proving the assertion about index length.

## Finite patterns

Enumerate the five crossing edges and the internal edges induced
on their endpoints. Each side has a multiplicity partition of five
with parts at most three. Enumerate all internal graphs respecting
degree three. Each side blocks at most six pairs by the calculation
of price_cut.md, so each must block at least four. Sort both sets
of labels by multiplicity, put the lexicographically smaller
partition first and sort the crossing edges by first endpoint.
Permute the opposite endpoints arbitrarily, retaining simple
configurations blocking every pair. For any subset of four edges,
try the three pairings on either side independently. A valid pairing
on each side contradicts the criterion. Running python3 -B
price_sharp.py gave 1,478 configurations including label repeats,
1,440 eliminated by this pairing test. The assertions identify
the remaining 30 and 8 configurations as the two types below.

* Eight sites. One side has five distinct endpoints. Four are
  split into two pairs, each pair crossing to a common endpoint
  on the other side. The four induce the complete bipartite graph
  between the pairs. Their two opposite endpoints are nonadjacent.
  Reflect so the five are on the left. Take the rightmost of the
  four, Q, and the other pair P,P'. Remove QV, PU, P'U and add
  PP', UV and QU. The new crossing lies within PU. Impossible.
* Six sites. Reflect so the left side has a singleton S adjacent
  to both double endpoints P,Q. On the right the singleton T
  is adjacent to neither double endpoint U,V, which are joined.
  The crossings are ST and all four edges between P,Q and U,V.
  Remove ST, PV, QU and insert PQ, TU, SV. This contradicts
  optimality if P precedes S or V precedes T, since SV is then
  covered by PV or ST. Exchanging names within the double pairs
  forces S first on the left and T first on the right among the
  indicated sites.

Only T can have another neighbor X. It must be on the right since
all five crossing edges are known. If X precedes T, the cut just
before T has at least six edges, impossible by price_cut.md. If
T precedes X, replace TX and PV by PT and XV. All four endpoints
are distinct and the old edges cross the cut just after T, so the
criterion applies. Thus T has degree one.

Finally different nontrivial components cannot span a common gap.
An edge of each across that gap permits the two-edge rewiring.
All sites are active, proving consecutiveness.

## Sharpness

For q=(−30,0,1,2,3,4) and the displayed degree sequence, the
component above has cost 2,924, the exact optimum. Forcing width
four raises this to 2,974 by the same dynamic program. This rules
out a universal four-stub limit. One can nevertheless retain only
four-stub states and allow a single additional transition from
the empty state to itself consuming the six special sites in
either orientation. Every retained path is feasible, and the
classification shows an optimum is retained. This reduces the
state bound per step to O(n⁴). No Lean verification.

Run python3 -B price_four.py. The implementation uses the four-stub
recursion with the special transition. It matches the original
five-stub search on 1,196 comparisons, comprising all positive
subcubic degree vectors through six sites with tied coordinates,
100 seeded larger instances, and four sharp examples including
repeated and reversed exceptional components.
