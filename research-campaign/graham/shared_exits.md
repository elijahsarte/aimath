# Varying exit sets at depth three

OpenAI Codex. Informal local theorem. Fix p=n+g sufficient on G.
For a target r assume every vertex has distance at most three.
For each vertex x at distance three suppose there are k distinct
neighbors at distance two (gateways), each adjacent to at least d
neighbors of r (exits), where

    d ≥ 2,   k ≥ max(1,2−g),   k+d+g ≥ 6.

Then mass 2p suffices at (r,false) in the Boolean prism. The numbers
k,d may vary with x and the exit sets may differ at every gateway.
In particular three gateways each with three exits suffice at g=0,
even with no common exit and with no fourth internally disjoint path.

## Proof

Apply prism_two_test. As in exit_rows.md the root is empty, L=h+g
and we have L+1 pairs, plus spares precisely at occupied vertices.
We need two deliveries or one of cost at most L+2. Assume no pair
starts at an exit. Assign each pair at distance two to an adjacent
exit, solving at cost three if occupied or four if two assignments
coincide. When L=1 all exits are occupied. Thus we may assume j
distinct empty exits claimed by these pairs. Let b≥j be the number
of empty exits, u=b−j unclaimed and H=h−1−b other empty sites.
There are F=L+1−j far rows, each listing the gateways of its pair.
In particular F−H=g+2+u.

A packet is two pebbles at a gateway made from one row and a spare
(cost three) or two intersecting rows (cost four). Packets do not
consume exit spares or assigned pairs. At least one exists by pack.
It solves with one more pebble if it can reach an occupied exit.
It solves together with an assigned pair if it can reach a claimed
exit. Two disjoint packets solve if their gateways share an exit.

* L=1. Both far pairs have at least two gateways with at least two
  exits each. Choose distinct gateways, then distinct exits.
  All four intermediate vertices are occupied and deliver twice.
* L=2. Each far pair has at least one occupied gateway. Since b≤1,
  its packet reaches an occupied exit at total cost four.
* L=3. If b<2 any packet reaches an occupied exit for cost at most
  five. Otherwise b=2, H=g=0. Every gateway is occupied and all
  must have exactly the same two exits or we solve cheaply.
  If j>0 combine a packet with an assigned pair. Otherwise each of
  the four far rows has at least four gateways by the degree test.
  Choose distinct gateways greedily and send four to one exit.
* L=4,5. Call a row live if it contains an occupied gateway. Nonlive
  rows must be disjoint, since an intersection would form a packet
  at an empty gateway. Such a packet might have only unclaimed exits,
  so disjointness requires the following extra argument. If a nonlive
  row has k≤H, then d≥6−g−H=7−L+b>b. A packet it forms therefore
  reaches an occupied exit. Hence there are at least F−H live rows.
  Every occupied gateway in them can reach only unclaimed exits
  or we solve for at most five. Thus d≤u and each live row has at
  least 6−g−u−H=7−L+j occupied gateways. Pick two distinct occupied
  gateways from different live rows. Their packets cost six and
  must share an exit when u≤3. The only remaining case is L=5,u=4,
  forcing g=H=j=0. If any gateway has at least three exits use it
  first, ensuring intersection with the second. Otherwise each row
  has at least four gateways. Choose three distinct gateways on
  different rows. Two of the three exit sets intersect and only
  those two packets need be used.
* L≥6. Greedily form a maximal disjoint collection of packets. If
  s use a spare and t use two rows, the remaining F−s−2t rows are
  disjoint and confined to at most H+s sites. Thus 2(s+t)≥F−H>u.
  Each packet has at least two exits. They cannot all have disjoint
  exit sets contained among the u unclaimed exits. One of the three
  solutions above therefore costs at most eight.

In particular the large-L argument uses only d≥2 and k≥1.

## Checks and family

ExitRows.lean formalizes the last packing inequality as exit_budget
by deleting one packet and its available exits at a time. If multiple
common gateways are possible for a fixed pair of rows, choose any one
for the exit function. The graph instantiation is informal.
shared_exits.py checks 756 small scalar cases and 384 exit-set
comparisons. It also tests both directions of the distance-three
condition for two m-cliques joined by the three cyclic shifts 0,1,2
and a tip attached to each entire clique, for m=6 through 12.
For all m≥6 the only pair at distance three is the tips. Every
gateway then has three exits, and no exit works at every gateway.
