# Two vacant exits and two possible vacant gateways at five holes

OpenAI Codex. Informal h=5 lemma under three_paths.md.
Suppose D has holes r,a,b,Z,Y with exactly a,b vacant
exits, Z a gateway to both, and a far token P seeing only
Z. Require packings only from far sites with a unique
shortest path. Then the prism test succeeds.

## Eliminating live offers

Exclude price seven or less. At most two tokens have live
offers at each of a,b, meaning offers via occupied gateways
or near claims. Thus at least two tokens see only vacancies.
In the presence of a live offer no second such token can
see Z, since two Z receipts match that live offer. Hence
a second vacancy-only token Q sees just Y. If Y leads only
to one empty exit then Q requires packed alternatives. Its
path to an occupied exit avoids Y and cannot use Z, so
costs at most five. Thus Y either sees both empty exits
or sees an occupied one. In either case two direct receipts
there from vacancy-only tokens are excluded by price seven.

This leaves exactly four live tokens. Neither vacancy can
receive an additional offer from one of them since another
live token could match, or an occupied exit would solve.
The four tokens fill two slots each at a,b. No near or
double claim is possible since another token could match
for six or less. The live donors thus have unique shortest
paths via occupied gateways to their respective exits.
Their packed routes to occupied exits can use neither Z
nor Y unless Y leads to an occupied exit. In that event
a receipt at Y through an occupied relay combines with Q
for six. This contradiction eliminates live offers.

If all six see Z use prism_five_common.md. Otherwise at
least one sees only Y. As above Y either has an occupied
exit, with only one input allowed, or reaches both a,b.
Assign every token to one of Z,Y it sees. Both receive
inputs. If the counts are odd and any token sees both
gateways, reassign it to make the counts even. The two
single-gateway donors ensure both counts stay positive.

## Routes and suffixes

A clean route runs from a donor to first exit a or b
avoiding both gateways Z,Y. A suffix starts at Z or Y
and reaches an occupied first exit avoiding the other
gateway. A donor path to an occupied first exit avoiding
both gateways immediately solves. The other five inputs
give two more arrivals by pairing at their gateways,
using only Z if Y has just one input. Thus the interiors
of clean routes and of donor prefixes reaching their first
gateway cannot meet any suffix beyond its start.

If there are no suffixes then any two prescribed tokens
can take clean routes with disjoint transit spares. Use
the unit transit and injection network of prism_shared_two.md.
After deleting one injection or one transit, take a
width_five.md bypass from a remaining source marking
Z,Y,a,b and any deleted transit except the start. It must
be clean, since an occupied first exit would give either a
direct solution or a suffix. Hence the cut has capacity
at least two. Choose the two tokens so that the remaining
counts are even, taking one of each for odd counts or two
from a common group for even counts. The four inputs still
available can match both clean arrivals.

For even counts any suffix suffices. Start it with two
inputs and use the four others for two arrivals at a.
Both gateways then serve a,b. Only odd counts remain.

## Five plus one

Call the majority gateway Z, interchanging names if needed.
It reaches both a,b. If Y has a suffix no majority donor
can reach Y before any exit while avoiding Z. Otherwise
its path and the minority input start that suffix and
four other tokens solve via Z.

If both gateways have suffixes, take a path from a majority
source avoiding Z. Such a path exists by n sufficiency as
in prism_four_free.md, since a single separating vertex
and r as holes defeat the base test with an extra pair at
the source. The path must be clean. Match this arrival
with two other inputs at Z and use the last two majority
tokens for its suffix.

If only Z has a suffix, take a bypass from the minority
source marking Z,Y,a,b. A clean route suffices as above.
The only alternative reaches Z first, avoiding Y. Use
this prefix and one Z input to start the suffix, retaining
four more Z inputs for the other delivery.

Suppose only Y has a suffix. As when both had suffixes,
a majority donor has a clean route by avoiding Z. Any
segment from Z to Y without exits would now solve. Use
two Z inputs to follow it and supplement with the minority
input at Y, continuing via its suffix. Erase loops along
this combined path. In fact an intersection beyond Y
would give Z its own suffix. The clean route avoids the segment's
interior since otherwise it could reach Y before Z. Match
that clean arrival with the last two Z inputs.

Thus Y is unreachable before an exit from the majority
donors, even via Z. Take three clean routes from majority
tokens. Delete up to two injections or transit sites in
total. From any remaining majority donor mark Z,a,b and
the deleted sites except the start. A bypass must be clean
since Z has no suffix. Hence the network has capacity at
least three. Three clean arrivals and a last arrival from
the two remaining majority tokens at Z can be made even
at both a,b, giving two deliveries.

## Three plus three

Here both gateways reach both a,b. If a clean route exists,
combine it with any suffix. Two direct inputs start that
suffix. Of the remaining three inputs at least two agree
on a gateway, matching the clean arrival.

Suppose then no clean route exists. Every donor has a
bypass via a gateway to an occupied exit, by marking
Z,Y,a,b. If a donor can reach the opposite gateway before
any exit avoiding its own, change its assignment using
that prefix. This gives even counts and the prefix cannot
intersect the interior or endpoint of any suffix, so the
even argument applies.

Consequently each gateway has a suffix. Seek one from
each with disjoint transit spares, including distinct
occupied exits as the last transit sites. Inject one unit
at each gateway, disable incoming edges to them, delete
a,b and give unit transit to every other nonroot vertex.
Either injection alone still gives a route. A transit cut
of size one is impossible by adding the deleted site to
the bypass marks Z,Y,a,b. Start off the deleted site,
possible since both single-gateway types occur. The bypass follows
one gateway with a suffix avoiding that site. Hence both
suffixes can be taken together, each started with two
direct inputs. This completes the informal proof.

Run python3 -B prism_five_pair.py. The exact audit checks
35 assignments, 17 parity and suffix budgets, and 10752
directed three-site networks with five injections. Of these
6432 have no cut of size below three and all permit three
routes with disjoint transit spares.
