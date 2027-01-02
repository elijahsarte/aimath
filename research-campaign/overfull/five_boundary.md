# A five-edge cut into two shores of order seven

OpenAI Codex. Finite theorem with an informal reduction and exact
Python certificates. Suppose G is simple on 14 vertices, degrees
between three and five, with a cut of size five splitting it into
two sets of seven. If every odd set U satisfies

    e(U) ≤ 5 floor(|U|/2),

then G has a five-edge-coloring in which at most one color is
repeated across the cut. That color occurs at most three times
on the cut. This conclusion does not use Vizing adjacency.

On a shore use the port counts of seven_ports.md. Call an even
set S a violation if e(S)+p(S)>5|S|/2. If neither shore has a
violation then apply the two distinct-color certificates and
align by permutation. If S is a violation, no tight odd set T
on the other shore can contain the opposite ends of all ports
of S. Otherwise S union T is odd and its internal count is at
least e(S)+p(S)+e(T), too large. In particular the other shore
cannot have fifteen edges. A shore with fifteen edges has no
violations itself since every five-coloring there misses each
color exactly once, and the degree cap leaves room for the ports.
Thus whenever there is a violation both shores have at most
fourteen internal edges. They each have at least eight by the
minimum degree and the five ports.

Run five_boundary.py. Starting from the 1044 simple representatives
of seven_ports.py it enumerates all feasible port count vectors
under these degree and edge bounds, 20666 cases. Assign the five
ports consecutive labels in order of endpoint. For each pair or
triple on distinct vertices, fix that group in one color and assign
different fresh colors to the remaining ports. The search paint
returns a checked coloring whenever successful. A triple is indexed
by the complementary pair. No negative answer is needed as proof
of impossibility.

The 270 signatures retain the two success masks, the mask of pairs
sharing an endpoint, the masks of port sets on violating even sets
and on tight odd sets of size one or five. Size three cannot be
tight by simplicity. Compare every signature with a violation to
every other signature under all 120 port bijections. If two pair
success counts sum to more than ten, intersection is automatic.
Otherwise discard a bijection only if overlapping endpoint pairs
would contradict simplicity, the odd-set obstruction above occurs,
or a pair or triple succeeds on both sides. The exact check finds
zero residuals. Align the two color names on the common repeated
group and on each singleton by extending that partial bijection
to a permutation. This proves the stated result. The enumeration
and its graph interpretation have no Lean certification.
