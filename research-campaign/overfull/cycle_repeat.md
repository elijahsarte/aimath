# Repeated port counts along a missing cycle

OpenAI Codex. Informal extension of minus_buffer.md. In its
exceptional cycle case the desired k-edge-coloring exists
if any two tips at distance one or two on a missing cycle
have the same port count. Consequently any remaining example
must have every missing cycle of length divisible by three,
with the counts 0,1,2 repeated in some order.

Complete with y as before. Each nonuniversal tip has exactly
two special edges in total, to x and y. Choose the two tips
a,b of equal port count p as B and write A for the other
tips, including the universal tip w. Put d=1 if ab is present,
d=0 otherwise. Each of a,b has 1+d missing pairs to A.
They have one or two common missing neighbors if they are
at distance two, and at most one when adjacent on the cycle.
In particular there is at most one missing neighbor peculiar
to each side. Write Dᵢ for the number of a,b missed at i.

## Color the core despite zero slack at common neighbors

First color the special edges by bipartite edge coloring.
Add edges inside A but hold back every edge of w. Process
the at most four vertices with Dᵢ>0 first, adding at each
one its edges to unprocessed vertices other than w. The
first leaf at an insertion has at most two special edges
and at most three ordinary edges already colored. Thus it
misses at least k−5 colors. Every other tip leaf reserves
its edge to w, except w itself which cannot yet occur in
a fan. For l tip leaves the missing count therefore exceeds
l+1, the maximum number of colored edges from the center
to the fan leaves by simplicity and the two special edges.

Next add the remaining edges off w. The first leaf now
reserves two edges to B and its edge to w, so misses at
least four colors including the insertion. All other tip
leaves still miss at least one. The same fan contradiction
works. Finally add the edges at w. Order these last edges
so those to common missing neighbors come first. For these first one or two
insertions use the common neighbor as center and w as first
leaf. Then w misses at least k−1 colors and at most one
other tip can have no missing color. This more than pays
for the two special edges at the center.

For all remaining insertions center at w, which has no
special edges. If c tips miss both members of B then at
most c other leaves have no missing color. The first leaf
misses at least 2 colors if c≤1 and at least 3 if c=2,
since in the latter case no private omissions remain.
Hence at least l colors are missing among the l leaves
against at most l−1 available. This completes the coloring
by the fan argument of fan.md.

## Prescribing the two sides

Balance as in pair_switch.md. The d perfect colors go on
ab. Each partial color appears at the two vertices missing
it, defining an auxiliary edge. At every core tip pair as
many opposite requirements as possible. At each of x,y
the two demands are identical since p is the same at a,b.
There is at most one terminal of each sign, from the private
missing neighbors. Thus all open trails have opposite ends
and the split is feasible without any exchange condition.

When no two positions at distance one or two repeat, every
three consecutive positions use all three possible counts.
Sliding this window by one position forces period three.

Run python3 -B cycle_repeat.py. The exact checks use 363
patterns of missing cycles with adjacent or distance-two
deletions through n=32, retaining a single cycle on the other
nonuniversal tips when present. The script verifies the
available slack at 86152 insertions, including 11 patterns
with two common missing neighbors. Exhaustion of words of
length three through ten finds 18 surviving periodic words.
The graph theorem is informal.
