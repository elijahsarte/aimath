# Independent packings at vacant two-exit gateways

OpenAI Codex. Informal continuation of prism_double_live.md.
At h=4,5 in the prism test, assume an original singleton
donor sees only a vacant gateway Z having two exits a,b.
With individual three-path packings as in prism_three_exits.md,
the test succeeds. No common choice of exits is needed.

If either exit is occupied, apply the occupied-exit argument
of prism_broad.md. The threshold five there just guarantees
an occupied exit. Assume both empty. At h=4 the only
nonroot holes are Z,a,b. The singleton needs three distinct
exits, but its packed route to an occupied exit cannot use Z,
so costs at most five, impossible.

## Five holes and two empty exits

In D let Y be the fourth nonroot hole. The route of the
singleton to an occupied exit must meet Y. As in
five_two_empty.md at least two tokens see only vacant gateways
by live capacity. If Y is far they are Z-only. Both send
there to use the occupied gateway and exit for price six.
Thus Y is a gateway leading to an occupied exit c. A direct
token there combines with the original singleton's packed
route to Y for price six. Hence two tokens see only Z.
No live or near offer at a or b remains, since two Z
receipts match it for seven. All six tokens see only Z.

The relays to Y coincide at W by price seven. As in
five_two_empty.md the alternative through W gives price
eight, and T is binary with seven holes including r,a,b,c.
For a or b use four direct Z receipts at will. Z is empty
in T and one of W,Y is empty there by the same proof.
There is at most one donor site over a T spare. If one
exists let it be X. Its other packed horizontal alternative
via S and an occupied gateway B ends at a or b. It requires
a T hole on S or B, since otherwise one X vertically supplies
that exit while four others send via Z. Neither S nor B is
a donor (no donor sees an occupied gateway). This exhausts
the holes, forcing all donors to be at X. If no donor has a
T spare all are again at a single site, since only one T hole
is still available. Select that site's own packing and apply
five_two_six.md. The choice of a or b in its direct path
can therefore be made consistently.

## Three empty exits at five holes

The nonroot holes are Z,a,b,c. Every Z-only token has packed
horizontal alternatives to c and to a or b, through occupied
gateways. Write d for the number of Z-only tokens. If d≥2
their direct receipts exclude other live or near offers to
either a or b. Thus the other tokens offer only c, so d≥4.
They cannot be near or double claims since either combines
with a packed offer at c for at most seven. All ordinary
offers at c and all packed c offers agree on the gateway C
when an ordinary token exists. At d=4 send one Z-only token
horizontally to C to join the two direct tokens. A second
sends to an ordinary gateway leading to a or b and the last
two send to Z, matching that exit. The two horizontal relays
can be made distinct. If both chosen routes use one site,
the second donor uses it for C and the first donor uses its
own other relay, with Z matching the resulting exit. Thus
we get two deliveries.

## Five or six Z-only tokens

Four direct Z receipts give price eight. As in six_vacant.md
and five_concentrate.md the T holes include r,a,b,c, using
the packed offers at c and four Z receipts at a or b.
With a sixth ordinary token L, it can reach Z via C and a
reversed packed c route, shortening if it is that relay.
Thus after spending two Z-only tokens vertically there are
still four offers to Z in D. Consequently Z has no T spare,
and at most one Z-only source has one.

If any Z-only source P has a T spare, use occupied_source.md
with its two packed horizontal routes. The route to c is
the one with the live assignment when L exists. An unblocked
T path from P to c is matched in D by five horizontal offers
or by four plus L. To either a or b four direct Z receipts
suffice. Thus both routes must hit the two residual T holes.
Neither blocker hosts a Z-only donor, so all such donors are
at P. Its individual packing supplies the coherent choice
of a or b. For L at the opposite relay the relabeling in
five_audit.md is available, though here a direct offer to
a or b is already impossible.

Otherwise all Z-only tokens lie at the two remaining T holes.
When L exists, L or C must be a T hole (transfer at L and
match the five c offers), so all five are at a single site,
and again its own packing suffices. In both concentrated
cases use five_concentrate.md or six_vacant.md with that
packing, treating c and the other horizontal exit as the
two ordinary columns and the chosen direct exit as vacant
at its gateway. The extra edge of Z is unnecessary.

For six tokens spread over two T holes use the three-pair
base experiment of six_vacant.md at the larger source X.
At an occupied first exit the reserved Z delivery works
unchanged. At a or b use two X tokens on the clean path in
T and all four remaining tokens via Z in D. At c all six
donors still have horizontal offers there, so the common
gateway and path replacement argument for an ordinary exit
in six_vacant.md applies without any choices at a or b.

## A single Z-only token

All five remaining tokens have live or near offers. None
can also offer Z since a different ordinary token has an
offer at a or b (at most two can use c). Match this with
two Z receipts for seven. A near or double claim isolates
its exit and cannot be at c by the Z-only packed offer.
Then four other tokens must be singletons in two doubled
columns. The packed alternatives of both donors on the
ordinary doubled column other than c must use Z at the
isolated exit and the designated C at c by price seven.
Their own direct gateway can have no different exit, since
both other exits have distinct direct claims. Split the
two alternatives as in five_claim.md with the claim and
Z-only token completing one delivery and C the other.

Without isolation fix any exit per occupied gateway. Every
exit is used and each has its own designated gateway by
price six. Any singleton's gateway has only its chosen exit,
since another exit is offered directly by another token
through a different gateway. The singleton's alternatives
must use the designated gateways at the other exits or Z,
which can only stand for a or b. Likewise the Z-only donor
uses C and A or B. The plain profile has one deficient
column and two doubled columns. A mixed profile has one
mixed token and one doubled singleton column. In either
case distinguish a,b from c.

Run python3 -B prism_double_vacant.py. It checks 240 plain
and 120 mixed alternative lists, up to exchanging a and b.
All permit two horizontal offers to distinct gateways, where
one token can offer both destinations. If the indicated
relays coincide, the flexible token uses its other relay
and the other token takes the shared relay to the flexible
token's original destination. The remaining four tokens
use direct edges. Either two ordinary gateways get three
receipts each, or Z gets two, one ordinary gateway gets
three and an ordinary gateway to a or b gets one. The
latter matches the output at Z. The exact lists certify
only the incidence calculation. The graph proof is informal.
