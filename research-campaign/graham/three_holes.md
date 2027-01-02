# Three holes with only two gateways and two exits

OpenAI Codex. Informal lemma in the setting of width_five.md,
now assuming only k,d≥2. We resolve the three-hole case for arbitrary
mixtures of rows. Keep n sufficient and total prism mass exactly 2n.
The earlier small-hole arguments force the three holes of D to
be the root and two exits e,f. All four pairs are far and every
row reaches both exits. Write a,b for two distinct gateways to
e,f whenever a common two-gateway row is under discussion.
The two gateways admit these assignments by PathWidth.matching.

Both exits have zero stock in T, since any three pairs send two
to either B exit. Whenever some exit has different gateways
available from different rows, a price-six packet exists, so B=D
and T has precisely five holes. Four distinct gateway representatives
give a solution exactly as in width_five.md. If they do not exist,
Hall gives either three rows on a common pair of gateways, or all
rows on at most three gateways.

## Four rows with both gateways common

First treat the case with every row on the same two gateways.
A price-seven packet exists, hence reverse compression has at most
n+6 pebbles. Since |D|=n+5, there is at most one extra pebble after
reverse compression compared with D. We handle the extra pebble
before drawing any conclusion about T's support.

If there is a path from a source x to r avoiding both exits, use it
in B with one pair. If it uses a or b start via the last of them,
which is adjacent to x, and follow the suffix. The remaining three
pairs via the other gateway solve again. Thus e,f separate every
source from r. For each x there are paths to an exit avoiding both
gateways and avoiding any one further prescribed internal vertex z
outside the four sites. Indeed use the bypass fact with Z={a,b,e,f,z}
and stop at the first exit. In particular at least two different
last predecessors other than a,b occur. These predecessors cannot
be far sources.

If reverse compression has an extra pebble, work solely in B after
that compression. Choose one bypass P from x to an exit, say e.
The extra pebble can travel to the first point of P or {a,b,f,r}
along any shortest path to this union, since all intervening sites
have a spare. If it reaches P, continue to e using the spares on P.
If at f leave it there. One regular pair via the corresponding
gateway and three via the other solve. At r only one more delivery
is needed. If it reaches a, send one to e using a's spare, then
another via P and two via b using three pairs. If it reaches b,
send one to f using b's spare, and a second using two pairs via b.
The other two pairs reach e via a and P. All uses of P start with
the chosen pair at x when needed. Thus an extra pebble always
suffices, regardless of the distribution in T.

We now have B=D and T binary with five holes. For each source x,
one bypass predecessor must be occupied in T unless both remaining
holes beyond r,e,f are such predecessors. If one is occupied,
follow its B prefix, use its B spare to transfer one vertically,
and then its T spare to send to the T exit. Three other pairs send
two to the B exit and transfer one vertically. Otherwise x and a
are occupied in T. Send one B pair across at x to send one from
x to a in T. Three B pairs at a combine with its spare to send
two vertically, so T now has four at a. This finishes this case.

## Three common rows and another gateway

Take a,b common to three rows and let c outside this set be offered
by the fourth to e, exchanging labels if needed. Price six follows
via a,c. The site c must be empty in T, since the fourth pair can
use its spare in B to transfer one vertically, and the other three
can send two to the B exit via a. For any source x of the common
three rows, x and a cannot both be occupied in T. Otherwise transfer
one pair at x, travel through a to e in T, and combine with one
vertical delivery from e via a,c in B. Therefore the fifth T hole
is x or a.

Choose a bypass from x with Z={a,b,c,e,f}. If it uses none of Z
or uses c alone, make one B delivery along it (in the c case start
from the fourth pair via c). In the former case the remaining two
common pairs and fourth pair solve via a,c. In the latter three
common pairs solve via a. If the sole site is a or b, send the
three common pairs there and transfer two vertically to use the T
suffix. If it is f, deliver to f via the B prefix and via b, and
to e via a,c. If it is e, follow the B prefix to the last predecessor
and transfer there to reach e in T. That predecessor is outside Z
and differs from x since x is far, so it is occupied in T. Use a,c
for the other delivery to e across layers.

## Three gateways without three common rows

It remains to handle three gateways overall. Since there is no
triple on a common pair, each gateway occurs in at least two rows.
Choose a common exit of two gateways a,b, possible by pigeonhole.
Choose any row offering a. If two distinct remaining rows can
supply e via different gateways then a must be empty in T by the
vertical construction. Otherwise the remaining three rows each
offer exactly the same single gateway at e. If that gateway is b,
this contradicts a occurring at least twice. If it is a or the
third gateway it contradicts b occurring at least twice. The same
reasoning applies to b. Hence all five holes are r,e,f,a,b. Every
source x is occupied in T, so use the bypass with these four nonroot
holes. If no hole occurs use T directly. At a sole gateway hole, transfer one pair at x to follow the
T prefix. Among the at least two rows offering that gateway, one
remains unused even if the original pair was one of them. Send it
there and combine with the B spare to transfer vertically. This
gives two to start the T suffix. At a sole exit hole use the T
prefix and any three remaining pairs via that exit as before.

three_holes.py checks all two-exit incidence systems on two through
five gateways up to row permutations, with global exit choices fixed
per gateway. These are exact finite checks of the classification,
not a Lean proof of the routing theorem.
