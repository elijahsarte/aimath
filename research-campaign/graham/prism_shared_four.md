# Four direct inputs at an occupied two-exit gateway

OpenAI Codex. Informal lemma in the prism test of three_paths.md.
Let the D holes be r and three exits a,b,c. If four tokens
are far and see an occupied gateway G to a,b, the test succeeds.
No packed paths are required. This supplies a correction to
the four-hole argument with just one C-only token in
prism_double_live.md. Matching at a via G spends its spare,
so the remaining three direct inputs alone would fall short.

Three direct inputs and the spare at G give price seven, so
in a failure T is binary with six holes including r,a,b.
At every one of the four sources x at least one of x,G is
a T hole. Otherwise transfer vertically at x and follow G
to a in T. The other three inputs match by a transfer at a.

If all five see G use prism_shared_five.md. Otherwise the
outside token is either a near claim on c or at a far site y
seeing a gateway C to c. An exit token solves cheaply, an
occupied exit claim also does, and a claim on a,b through
any gateway other than G or from a near token matches one
of the four inputs for at most six. Any further exit of G therefore solves cheaply.
Retain one outside
offer.

## Bypass

Fix one of the four sources x. Start with the marks G and
all nonroot T holes except x. There are at most five. In
the far case if y is marked replace y by C when c is a T
hole, and by c otherwise. In the latter case C must already
be a T hole since a D receipt from y at C could transfer
there and follow via c to r in T. If c is a T hole and both
y,C have T spares, use the base experiment below instead.

Take a bypass from x as in width_five.md and stop at the
first exit u. It meets at most one mark. At an exit outside
a,b,c follow the path in D. If it avoids G the remaining
three direct inputs supply another delivery. If it uses G
then u has a T spare, so transfer at u and solve. At a,b
the predecessor has a T spare and G was avoided. Transfer
there with the D spare, send on to u in T and match by
three other inputs via G in D.

At c with a near outsider, when G was avoided use the path
in D and the near claim for a pair at c. Three additional
inputs solve again via G. If G occurs then c and its
predecessor have T spares, so transfer at the predecessor.
In all these arguments a transit consumes a spare without
disturbing any initial pair, even at a donor site.

In the far case at c with a T hole, both c and C were
marked. The path therefore avoids C and G. Match in D
with the outside offer via C and solve again through G.
If c has a T spare and its predecessor also does, transfer
at the predecessor. Otherwise this predecessor is marked,
so G is avoided. If the predecessor differs from C, the
path avoids C too and the same D match works. If it is C,
then c was unmarked and y has a T spare. Transfer at C
from the D path and at y with the outside token. Send from
y to C in T. The resulting two T units there solve via c.

## Base experiment

Here c is a T hole and y,C have T spares. Besides r,a,b,c
the two T holes include G or every one of the four sources.

Choose J as the other T hole after accounting for G or
one of the sources. Put singles off r,a,b,c,G,J in the
base graph and add three of the four direct pairs. This
has mass n. As in transit_cut.md take the first pair on an
exit u. If u is occupied in T, replay in D and transfer
at u. If u=c replay and transfer there too. The outside
token goes vertically at y and follows C in T to match it.

Every remaining possible u is a,b or an occupied D exit
at J. Indeed a source is far. All such u are vacant in
the base experiment. Of the two arrivals at u at least one
uses only one of the three starting pairs. Its clean path
avoids G,J internally and meets no earlier exit. In D it
delivers via an occupied exit leaving three inputs through
G, or transfers at the predecessor of a,b with a T spare
and matches via G as in the bypass. A T hole at a source
other than J cannot be the predecessor since it is far.

Run python3 -B prism_shared_four.py for contracted path
and stock checks. These do not certify the graph argument.
The exact audit has 113 local hole profiles and 26072 cases,
including 164 routes that use y for a second vertical input
and 848 checks starting with a replayed pair. It retains
G,C,y and two transit labels, using d for another exit.
