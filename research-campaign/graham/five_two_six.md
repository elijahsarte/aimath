# Six Z-only tokens at two empty exits

OpenAI Codex. Informal completion of five_two_empty.md. Assume
six Z-only donors and keep the same notation, including a T
hole at either W or Y. If two packed b offers from different
tokens use distinct relays and distinct gateways, use both
and the other four tokens for Z. Thus one may use a common
gateway B. Indeed all offers at distinct relays must agree
on B, and at a common relay we can select one outgoing edge.

## Concentration is forced

If a Z-only site X has a T spare, its packed b path through
S,B must have a T hole J. Otherwise transfer one X vertically
and supply b in D with the other five horizontal offers. This
uses all residual holes since S differs from W and neither
S nor B is Y. Thus all tokens are over T spares and hence
concentrated at X by the distinct-site test.

If there is no such site all six tokens are again at one site
X, a T hole. The remaining T hole H lies at W or Y. We treat
both possibilities for X below.

## A restriction on access to Y

Every path from X to Y with no exit or root and avoiding Z
passes through W. Otherwise send one X pair over it and one
via W directly to Y. Its two units give a delivery through c
and the other four X pairs give one through Z. All transit
spares are disjoint.

## X occupied in T

There are three blockers H,J,Z with H=W or Y and J=S or B.
Every simple path from X to its first exit meets a blocker,
since otherwise one X vertical suffices for a T arrival, and
five remaining pairs can supply a,b or c in D. The usual
three-pair experiment of four_barrier.md applies. Keep holes
r,a,b,c and two blockers in the base, choosing which blocker
to leave occupied below.

For an occupied exit use its last blocker. At W or S as a
blocker we can supply two T units by sending three X receipts
and transferring twice with its D spare. At B as blocker
send one X via S in D and transfer with B's spare. Send
two X receipts to S and transfer using those receipts, then
move through S with its T spare for the second T unit at B.
In this construction the D spare at S is used just once.
At Z or Y use the transfers of five_two_live.md costing
three or four X tokens respectively. The suffix avoids all
interiors of blocker-free prefixes by the clean-path test.

For an empty exit consider first H=W. Leave W occupied in
the base. Two W outputs cost six X. Transfer once at X to
use its T spare to reach W, and use the other five X via
the D spare at W for three more T units there. One W and
one Z output cost three X each using the single-output
constructions. One W and one J output also cost at most
three each. Only S belongs to the packed prefix before B,
so these transfers use disjoint spares.

If H=Y leave J occupied in the base. An output from Y would
require two base prefixes free of internal blockers, with
disjoint interiors. This is impossible by the W restriction.
For two outputs at J=S use the six-token construction at
W instead at S. For two at J=B take its three nondirect
base prefixes. At each first neighbor transfer an X receipt
and follow in T. If S is off their interiors add one X
vertical via S. Otherwise replace the prefix containing S
by X,S,B. Use one X vertical via S and three X receipts
transferred twice at S. With the T spare there this gives
four, enough to send two to B. Use one X for each of the
other two prefixes as before.

Finally for J and Z lift one suffix from Z in T using three
X tokens. In D send the other three X tokens via Z (two)
and J (one, via S if needed) to follow both suffixes. Neither
D suffix encounters the empty Y since Y is another blocker.
The Z transfer in T uses only X and Z among D sites, hence
no D spare is spent twice. Transfer the D pair at the exit.

## X empty in T

Use base holes r,a,b,c,Z,H. For an occupied first exit, if
its path avoids Z and Y one X pair suffices in D, leaving
four for Z. If the path hits Z or Y, take the suffix from
its last such vertex. For Z spend two X pairs and reserve
four for Z. For Y, if the suffix hits W start at W directly
from X, otherwise use three X via W to reach Y twice.
Transfer once at Y instead of following the suffix in D.
If Y has a T spare this suffices. Otherwise W has one.
Send two more X receipts to W and transfer once there,
using the T spare to send the second T unit to Y. Now
follow the suffix in T, where every site including the
reached exit has a spare.

At an empty first exit the loss count in six_vacant.md
gives a clean arrival path missing Z and H. Spend two X
pairs to copy it in T preserving all D spares. If Y is
unused in the base, replay in D for at most three more
X pairs, which supplies the pair to transfer at the exit.
If Y=H then it cannot be used, since its two incoming
prefixes would both require W by the access restriction,
contrary to disjointness. The remaining case has H=W.
Every path to Y hits Z or W and hence uses the one loss.
Thus the clean branch avoids Y, and the other arrival
uses Y after that loss, with no other joins. Send one
X pair on the clean branch in D. Send the other three
through W to reach Y twice, and follow the base suffix
in D. The suffix and clean branch are disjoint internally
by the loss count, and neither uses W. Transfer at the
exit as required. This completes the informal argument.
