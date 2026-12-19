# Six donors whose only gateway is vacant

OpenAI Codex. Informal prism lemma for independent audit. In the
setting of five_split.md replace its live hypothesis by six far
tokens each seeing only Z. The prism solves even when the relay
matching of relay_interval.md fails.

## Two layers force concentration

Use the h=5 odd test D with holes r,a,b,c,Z and Z leading to c.
Four pairs to Z deliver for eight, so failure requires the exact
binary target layer T with seven holes as in five_triangle.md.
Each donor has packed horizontal alternatives to a and b. Indeed
a route to an occupied exit would solve for at most five. Each
alternative uses one occupied far relay and an occupied gateway.

For either exit fix these six alternatives. Two distinct relays
offering different gateways deliver with two tokens, leaving
four for Z. Thus we can use one common gateway A for a, and
likewise B for b. If all relays coincide pick any indicated edge
at that site, and otherwise compare every pair of distinct sites.
Six tokens sent through the relays give at least three receipts
at A since a relay receiving j sends ⌈j/2⌉. Hence a is empty in
T or we could transfer a pair vertically there and solve. Likewise
b and, by four direct tokens, c. The target r is empty too.

Reserve four direct tokens to put a pair on c in D for vertical
transfer. If Z has a T spare, any other token at a T spare can
go vertically at its source and via Z to c in T. Two tokens at
the same T hole also suffice by going vertically twice. Failure
would require six distinct further T holes with only three left.
Thus Z is a T hole. Two tokens at distinct T spares give two units to Z in T.
For coincident transfers use occupied_source.md, which resolves
the case of any T-occupied donor site. In the remaining case at least five tokens sit
over the two remaining T holes. Call these X,Y with multiplicities
x≥y, so x≥3 and if x<5 then y≥1.

## A base experiment with six holes

On the base graph put one everywhere except r,a,b,c,Z,X's fellow
hole Y, and add three pairs at X. This has n pebbles. Stop a
solution at the first pair on any exit. Moves before this never
depart from an exit or r. We can take an acyclic ancestry by
deleting directed cycles from move counts and executing in
topological order. All active paths start at X.

If the first exit is occupied in D, send along any such simple
path in D. If it traverses Z start instead with two direct tokens
to Z and follow the suffix. All other internal sites have D spares.
This gives a delivery and leaves four tokens for the usual Z
delivery. Dispatch original pairs first, preserving their spares.
In particular this handles Y itself being an exit outside a,b,c.

Otherwise the reached exit e is a,b or c. Two arrivals there
use at most three initial pair moves from X. At any internal
vertex with j inputs the outputs number at most ⌊(j+1)/2⌋,
and at Z,Y at most ⌊j/2⌋. Thus total losses (inputs minus
outputs) are at most one. A used internal hole consumes this
entire loss, has two inputs and one output, and all other
internal vertices then have one input and one output. In that
case one arrival follows a clean path avoiding both holes. With
neither hole used every arrival path is clean.

A clean path from X to e gives a T arrival for two X tokens.
Send both in D to its first neighbor, then vertically from that
neighbor using the two receipts, leaving its spare intact.
Continue in T, where every internal site has a spare. We need
two D arrivals at e for the other T arrival. If x≥5 just replay
the base solution with three more X tokens. Otherwise Y is a
donor, so assume 3≤x≤4 below.

## Replace the two spent tokens

If an internal hole was used, reproduce the clean arrival with
one X token. Reproduce the other arrival from the hole onward
with two other tokens at Z, or one Y token from Y. The suffix
and clean path are internally disjoint by the loss count.
If e=c and neither hole was used, combine a clean arrival with
two direct tokens via Z. These constructions use at most the
four remaining tokens.

Suppose e=a, with b symmetric, and no internal hole was used.
If some path in the ancestry avoids A, one remaining X token
can follow it, and any of the other three tokens can supply A
via its assigned relay off the path. If all three relays lie
on the path, take one latest on it and send its token along the
suffix instead. A strictly earlier relay supplies A separately.
If all coincide send three to that relay and use its spare to
split two outputs, one on the suffix and one to A. The suffix
avoids A and both outputs give an arrival at a.

Finally suppose every ancestry path passes through A. Two
outputs from A require three inputs, consuming the entire
loss. Thus there are three internally disjoint paths from X
to A. The 6−x donors outside X use their assigned relays to A.
If they use j distinct sites, they give at least j receipts and
also at least ⌈(6−x)/2⌉. They block at most j of the three paths,
since each assigned route has just one transit before A. Original
pairs leave source spares available. Use the remaining x−2 X
tokens on unblocked paths as needed. Indeed

    max(j,⌈(6−x)/2⌉) + min(x−2,3−j) ≥ 3.

This supplies two arrivals at a, completing the proof.

The stock count, path replacement and suffix cases are finite
checks in six_vacant.py. They do not certify the graph argument.
