# Three or four direct offers at a vacant two-exit gateway

OpenAI Codex. Informal lemma at h=4 in the setting of
prism_double_three.md. Assume the packing hypothesis only at
far sites with one shortest path. The D holes are r, a,b
(exits) and Z, a gateway with exactly the two exits a,b.
One far token P sees Z as its only gateway. If at least
three of the five tokens can send directly to Z the test
succeeds.

Use prism_double_all.md if all five can. Write d=3 or 4 for
the number with this option. Exit tokens solve cheaply. A
near token at a gateway would claim an empty exit and match
two Z receipts for six. Thus all tokens are far. Each of the
5−d outside tokens offers either a flexible occupied gateway
to both exits or two distinct occupied gateways each to a
single exit. Indeed an occupied gateway cannot lead to an
occupied exit by price four. A sole single-exit gateway would
require packed paths to three exits, one occupied. That path
cannot pass Z, hence costs at most five.

One outside receipt and two direct Z inputs give price seven.
Consequently T is binary with six holes. With d=4 the holes
include r,a,b since Z alone can produce two arrivals at
either exit. With d=3 the outside rows together offer both
exits. Otherwise each row has two gateways to the same exit
and they combine for six. Thus again r,a,b are T holes.

## Four Z inputs

Z is a T hole. Otherwise send two inputs there, transfer
vertically and follow to any exit offered by the outside
token. Two other Z inputs and the outside token give the
matching pair in D. Now take a width_five.md bypass from
the outside source marking all nonroot T holes except the
source. Stop at the first exit. If Z occurs, transfer twice
at Z using all four direct inputs and follow the T suffix.
If a or b occurs transfer at its predecessor and follow in
T. The four Z inputs give the matching transfer. Otherwise
follow the D path for one delivery and use Z for another.

## Three Z inputs

Write x for the site of P. One of x,Z is a T hole since
otherwise transfer at x and follow via Z in T, matched by
the other two Z inputs and one outside offer in D.

Take the bypass from x marking Z and all nonroot T holes
except x. At most five marks are required. If Z occurs on
the way to a first exit, that exit is occupied in both
layers. Start at Z in D with two direct inputs, follow the
suffix to that exit and transfer there. If a or b is
reached, the first neighbor on the path is far since x
has only the gateway Z. Transfer at that neighbor using
its spare and follow the occupied T suffix to the empty
exit. This leaves all outside gateway spares intact. Two
Z inputs and an outside offer to the same exit in D give
the matching transfer.

Any other first exit u is occupied in D. If also occupied
in T, simply transfer there after following the D path.
Thus u is the sole mark. When the path uses no retained
outside gateway, follow it for one delivery, leaving two
inputs to Z and an outside offer for a second. Otherwise
take the last retained outside gateway G on the path.
Start the suffix at G with an outside token, keeping the
other outside token with an offer at a different gateway.
The latter can match two direct inputs at Z, since the
suffix avoids all other retained gateways.

This choice is possible except for two identical rows
consisting just of G, flexible to a,b. Now G is occupied
in T since the path meets u. Each outside source is a
T hole. Otherwise transfer vertically at that source and
follow via G in T, using the other outside token at G in
D and two Z inputs to match it. The T holes include
r,a,b,u and one of x,Z, so both outside tokens are at
the same T hole y. Follow the path from x to u in D and
transfer there. Transfer both outside tokens vertically
at y. Follow via G and along the T suffix to u with the
two units at y. The suffix is free of T holes until u,
since it lies on the bypass. The two arrivals suffice.

Run python3 -B prism_double_mix.py. Number every used
outside gateway in at most four positions, enumerating
each as a,b or flexible, with one flexible or two ordinary
offers per row. Of 175 labeled two-row profiles, 160 match
for six. In the remaining 15 profiles there are 52 choices
of last gateway admitting a restart with a different
gateway retained and one common exceptional gateway. The
script also checks five one-row profiles and four marking
budgets. The graph argument remains informal.
