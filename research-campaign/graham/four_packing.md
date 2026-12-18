# Four short paths suffice for the prism

OpenAI Codex. Informal theorem, pending audit. Let n suffice on
an n-vertex graph. Suppose r has eccentricity at most three and
every far vertex with a single gateway has four internally
disjoint paths of length at most four to r. Then 2n suffices
above r in the prism.

Use the odd test with h holes. Through two holes use two_holes.md.
For h=3,4 a token at a single-gateway source has a packed path
with all internal spares, costing at most five. In the absence
of such tokens use two_gateway_prism.md for these small cases.
For h≥6 the unique sources have three alternative paths by
discarding the path through the unique gateway, if present.
All remaining paths descend after one horizontal step. At h≥9 growth_sum.md
and nine_holes.md use just two such alternatives, with no final
exit restriction. At h=6,7,8 use six_holes.md, seven_holes.md and
eight_holes.md with the own-exit clarification below.

## An alternative may return to the original exit

The three alternatives at an exceptional donor have distinct
intermediates, gateways and exits, with none using the original
gateway. They might include its original exit. In that case
the transfer diverts one receipt from the original emitter,
leaving two units at it. Retain its initial unit if present.
The old emitter's output costs at most four, or three when
initially occupied. The new one costs four through an occupied
gateway and five through a gateway with a direct receipt.
Thus the same bounds apply as for an external landing on a
nonemitter. In the six-hole width argument an occupied gateway
gives price eight even with an empty original emitter. The
three additional holes on the alternatives still exclude the
original gateway. In the seven- and eight-hole common vacancy
cases one may choose two donors outside the destination from
the three available, independently of whose alternative was
selected. In the eight-hole matched case at most one of the
reserve and the transferring donor is local, so price ten
still suffices. No count uses separation between the original
exit and its own alternative beyond these delivery steps.

## Five holes

There are six labeled pair tokens. In absence of a token at a
far single-gateway source use two_gateway_prism.md again. Fix
one such token x and its four paths. Exclude delivery for seven
or less. Each path hits exactly one of the four nonroot holes
and all are used. Every vacant exit occurs as the last neighbor
on its path: a path might visit an exit earlier, but one may
truncate there, retaining disjointness, and the same hole count
applies. An exit token solves immediately. A token at a gateway
must lead to a vacant exit, where it combines with the prefix
from x for at most six. Hence all tokens are far.

No other token can use an empty gateway. Indeed the path from
x through that hole sends one there for at most three, the
other token sends one for two, and the occupied suffix uses at
most two spares. If the other token starts on that suffix, its spare is still available. Every occupied gateway reachable by a token
leads only to empty exits. For each exit f, record every token
having an occupied gateway there. At most two tokens occur:
two through different gateways cost six, three through the
same gateway cost seven. Two tokens necessarily use the same
gateway there and cannot have another gateway to f.

Even a lone token at f cannot have two occupied gateways there.
This is immediate for x. Otherwise use x's prefix to f and the
lone token via a gateway off that prefix, costing at most seven.
If both gateways were on the prefix then the first would be
adjacent to x (the prefix has at most three edges), making x
another token at f. Thus a token with just one recorded exit
has a single gateway. The only possible unrecorded token is x.

## Picking two doubled exits

If x is unrecorded its gateway is vacant so at most three exits
are empty. The five recorded tokens must fill three exits with
multiplicities 2,2,1 or have six incidences. With six incidences
one token belongs to two exits and each exit has multiplicity
two. Select one of those two exits and the exit outside that
pair. In either case two disjoint doubled exits leave x and
one single-gateway donor.

Otherwise six nonempty rows occupy at most four exits, each with
at most two incidences. We need two doubled exits with disjoint
token sets leaving two singleton rows. This is the exact finite
lemma four_packing.py. It enumerates the nonempty row masks as
multisets, since reordering the six tokens does not affect the
assertion. There are 60 feasible patterns, including one on
three exits. In particular no extra restriction on the chosen
masks is used.

## Delivering twice

Write A,B for the common gateways of the two doubled exits f,g.
They are distinct, or four tokens could use f. The remaining
two donors are single-gateway sources, with no direct access
through A or B since those offers are full. From either donor
take a four-path packing as above. Its prefix to f must go
through A or the direct offer from one of the two tokens at f
combines with the prefix for price at most seven. Thus the prefix
starts with a two-step route to A through an occupied site.
The same holds for B. Neither intermediate can be A or B.

From the first donor take distinct intermediates a,b to A,B.
From the second take d to B. If a≠d use a,d. If a=d the second
donor can use a to A and the first uses b to B. Thus the relays
require distinct spares. The four direct tokens send two units
to each gateway and each relay adds a third. Including the
initial gateway spares both reach four. This delivers twice.
All initial pairs are distinct, so a transit site that is also
a source can dispatch its pair first.

FourPacking.lean checks the relay assignment and numerical
implications only. The incidence lemma is exact Python. The
graph argument is informal.

## Formal incidence step

IncidenceSplit.lean now independently proves the finite lemma
in terms of the fifteen nonempty mask counts. The sum of column
degrees exceeds six by at most two. A triple row consumes the
entire excess, in which case every column is doubled and one
can pair a column of the triple with its complement. Without
a triple, at least one partition into opposite pairs has neither
pair present as a row. If the degree sum is at least seven,
one side consists of doubled columns. At degree sum six all
rows are singleton and any two doubled columns suffice.

This also handles the unrecorded x case by adding a fourth dummy
exit offered only by x. It cannot be chosen as a doubled exit.
The formal statement concerns the mask multiplicities. Extraction
from the graph and lifting the split back to labeled tokens
remain informal.
