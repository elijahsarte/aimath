# An occupied common gateway with two empty exits

OpenAI Codex. Informal lemma under the prism test of
three_paths.md. Let the four D holes be r,a,b,Y, where
a,b are exits and Y is a nonexit. Suppose all five tokens
are far and see one occupied gateway G to a,b. Then the
test succeeds without any packed alternatives.

A three-input delivery at G costs seven. In a failure T
is binary with six holes, including r,a,b,G as in
prism_shared_five.md. Indeed five inputs and the G spare
can send three vertically to G. These would suffice with
a T spare there. Every path from a donor to an occupied
first exit d meets Y. Otherwise follow in D, then use the
remaining four tokens through G even if its spare was used.

## Choosing the base holes

Use a base graph configuration of singles off r,a,b,Y,G,J
and three pairs chosen among the five. This has mass n.
Call a gateway other than G,Y adjacent to a or b a candidate.
If at most one candidate is a T hole, choose J as that hole
when present. With no such candidate take an exit among
the last two T holes if possible, otherwise any of those
two distinct from Y. Thus J is a T hole. Any three pairs
will do.

Suppose instead both remaining T holes are candidates.
Seek two paths from different tokens to a,b, avoiding
r,G,Y, stopping at the first exit and spending disjoint
interior transit spares. Allow the same final exit. Two
such paths give two D arrivals. Three remaining tokens
and the G spare give two more, freely assignable between
a,b to make both counts even. Hence the test succeeds.

If there are no two paths, use the integral network of
transit_cut.md. Delete r,G,Y and every exit except a,b.
Absorb at a,b and give each other vertex unit transit
capacity. Inject each token separately with capacity one
after its source's transit restriction. All other capacities
can be two. A cut of size below two deletes at most one
injection or transit. If a transit at v is deleted take J=v.
A token may still start at v. An internal visit to v requires
the deleted transit. With an injection deleted choose three
pairs among the other four. With no transit deleted take
J as either remaining T hole. Now there is no path from
the chosen pairs to a,b avoiding Y,G,J internally before
the first exit. In this branch all other exits have T spares.

## First exit in the experiment

Use the first pair on an exit u as in transit_cut.md.
It replays in D, leaving the two unused tokens and the
spare at G. At a T spare this already solves by transfer.

At a or b one of the two arrivals uses only one starting
pair, so its path avoids Y,G,J internally. In the cut
branch this is impossible. In the other branch the last
predecessor must have a T spare by choice of J. Instead
of replaying, follow this path in D and transfer with the
predecessor's spare. Send on to u in T. Three other inputs
at G match by a transfer at u.

It remains that u=d is occupied in D and vacant in T.
We are outside the cut branch. If d=J the two arrivals
would again include a clean path, impossible since every
path to d must use Y. Thus the T holes are r,a,b,G,J,d.
In the base experiment d needs one arrival. In its ancestry
with at most three starting pairs, some leaf path uses at
most one merger. Indeed if the tree branches, at least
one branch at the last merger uses a single leaf. Every
leaf path visits Y and must merge there since Y has no
base spare. Thus the selected path avoids G,J internally.
Its starting source x is occupied in T. Indeed d distinct
from J implies that J was chosen as a candidate or an
exit, so no source is a T hole. The selected path from
x to d has T spares everywhere before d, including Y.

Replay and transfer at d. Transfer a reserve at its source.
If on the selected path just follow its T suffix. Otherwise
send it on to G in T. Send the second reserve directly to
G in D, and transfer with the preserved G spare. The two
T units at G send one to x. Follow the path to d. This
gives the second T arrival required.

## Consequence

If some token sees G as its only gateway, no other
token may claim a,b via another occupied gateway or as
a near claim by price six. An outside token must therefore
see only Y. If Y leads to an occupied exit use
prism_outside_start.md. If Y has both exits a,b use
prism_double_all.md, prism_double_mix.md or prism_double_few.md.
If it leads to only one empty exit the outside token has
a unique shortest path. Its three packed routes would need
three different exits. A route to an occupied exit avoids Y
and solves for at most five. Thus under the packing condition
only at unique shortest paths the reduction to five inputs
is complete.

Run python3 -B prism_shared_two.py for the finite checks.
The cut argument and the base experiment remain informal.
The exact audit tests 10752 directed three-site networks
with five injections, four exit assignments, 36 residual
hole choices, three small merger trees and 2826 reserve
transfers after replay. The latter reuse the stock checker
of prism_shared_five.py with Y inserted along the path.
