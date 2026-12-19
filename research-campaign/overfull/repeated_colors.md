# A test for every prescribed equality pattern on a small cut

OpenAI Codex. Exact Python evidence and informal reduction.
Allow arbitrary repeated endpoints on a 7+7 cut with at most
five edges in a simple graph of maximum degree five. Prescribe
a partition of the cut edges into classes that must receive
equal colors within a class and different colors across classes.
At most two classes contain more than one edge. Write r for
their number. The following test is necessary and sufficient.

1. Each repeated class must be a matching. On each shore,
   choose one internal matching per repeated class, avoiding
   the vertices of its cut edges. The internal matchings must
   be edge-disjoint. Permit empty matchings.
2. Delete these internal matchings and the repeated cut classes.
   Regard the remaining cut ends as ports. Put k=5−r. Require
   at most k ports, and degrees including ports at most k.
   For every odd S require e(S)≤k floor(|S|/2). For every
   even S require e(S)+ports(S)≤k |S|/2.
3. Accept if some such choices exist separately on both sides.

Indeed remove the whole color classes in any solution to obtain
these requirements. Conversely apply seven_ports.py at k=3,4,5
to the remainder. It verifies the respective 3374, 31359 and
167270 maximal assignments by explicit coloring. The coverage
proof of seven_ports.md carries over with the additional check
of internal odd subsets of sizes three and five. The remaining
cut edges now have distinct colors, so permute one shore's
palette to align them. Restore the repeated classes in their
own reserved colors. This gives the desired coloring. One may
test all 52 partitions for five cut edges, recursively placing
each edge into an existing or a new class. No general claim
that one of the patterns must pass is made.

## A failed simplification

One cannot choose a repeated pair just by testing whether its
color can cover every saturated vertex and the two prescribed
endpoints avoid lying together in a tight odd set. Take K₅ on 0 through
4, plus edges 35,45,56. Put ports at 2,5,5,6,6. Repeat a color
at 2 and 6 only. All the original distinct-color inequalities
hold. A valid local matching for saturation alone is 35,04,
together with the prescribed ports (vertex 1 is unsaturated).
However each color in K₅ has to occupy two edges there, so
the repeated color misses only 2 on the clique. Vertex 5 has
degree five including ports. Its two ports cannot use the
repeated color and neither can its edges to 3,4,6. Impossible.
The alternative repeat at 2 and 5 passes. Run repeat_test.py.
