# Independent packings from gateways with at least three exits

OpenAI Codex. Informal extension of prism_broad.md. At a root
of eccentricity at most three in an n-sufficient graph, assume
each single-gateway far site has three internally disjoint paths
of length at most four to r, including its direct path. Assume
simultaneous exit choices as in prism_local.md only for sets of
at most six such sites whose gateway has **at most two exits**.
Then 2n pebbles suffice at either prism target over r.

Call a single-gateway donor wide if its gateway Z has at least
three exits. Use prism_broad.md when Z has any occupied exit.
Its proof uses the threshold five only to ensure such an exit
exists. In that branch the presence of even one such donor
solves independently of simultaneous choices at all other
sites. With no wide singleton in D use prism_local.md. In
four_last_singletons.md an extra unit at a wide far site with
only one gateway creates a pair in the reverse compression.
It solves through any occupied exit. Otherwise it can match
one of the three ordinary direct offers through a different
gateway, for at most six since all gateways are occupied at
that endpoint.

It remains to handle h=4,5 when all exits of Z are empty.
As usual discard a delivery costing h+2 or less, and any two
deliveries in D. When Z is occupied no other donor can claim
any of its exits directly via a different occupied gateway, by
price six. A near claim there combines as well.

## No vacant gateway

At h=5 with all four nonroot holes at exits, at most two tokens
can see Z by price seven. All others must offer the at most
one remaining empty exit, which also supports at most two.
Thus this case is impossible.

At h=4 all nonroot holes are the three exits of Z. Every donor
must use Z alone. Three direct returns there give a delivery
for seven via any of those exits. Consequently T is binary with
six holes, including r and all three exits. Z is a T hole
too, since five receipts and the D spare can transfer three
units there. Use the six-hole experiment of four_universal.md.
In fact it simplifies. A path from a donor to any occupied
first exit in D gives one delivery and leaves four direct donors
at Z for the second. Put three donor pairs and all T spares
on the base. The first pair at an exit thus needs two arrivals,
so one of them uses a single original pair through T spares.
Transfer at its first neighbor in D with that neighbor's spare
and finish along the clean path in T. This neighbor is not Z
since Z has no T spare. Three other tokens via Z in D supply
a pair at the same exit to transfer vertically.

## Three empty exits at five holes

If Z is occupied the fourth nonroot hole can support nonlive
offers only when it is another gateway. At most two tokens
offer Z, and only the vacant gateway can receive the other
four. Two such receipts send a unit to any chosen exit of
that gateway. An occupied exit solves at once, otherwise a
direct offer through Z matches the unit for seven.

So let Z itself be vacant. If two or more tokens have direct
offers to Z and one token has a live or near offer, reserve
that token and send two others to Z, matching the live or
near offer for at most seven. Here the two others exist
because the wide singleton sees only Z. If exactly two offer
Z and the live offer is from the other one, take instead a
token outside those two. It has a live or near offer. This
leaves either all six Z-only or one Z-only and five ordinary
tokens without a Z offer.

With all six Z-only, four direct inputs at Z can choose any
empty exit to make a pair. Thus T is binary with seven holes
including r and all three exits. As in six_vacant.md, Z is
also a T hole. For a donor site occupied in T use the
six-token argument of occupied_source.md. Its two disjoint
horizontal alternatives come from that site alone. Whenever
a T route to an empty exit is available, four other tokens
suffice at Z regardless of the exit. This forces both remaining
holes to block these alternatives and all tokens to stand at
that site, and the final blocker proof there applies. Otherwise
all six tokens lie over the two residual holes. Put the base
three pairs at the larger source X as in six_vacant.md. The
occupied-exit case is unchanged. At an empty exit the clean
path there costs two X tokens for a T arrival. The four
remaining tokens via Z in D supply the second by transfer.
Neither argument requires a common choice of exit at Z.

## Five ordinary tokens

Fix one arbitrary exit at each occupied gateway. A near claim
or two gateways offered to one exit by one donor isolate that
exit. The remaining four slots force four singletons on the
other two exits. Their packings each use all three empty
exits since any route to an occupied exit would solve. At the
isolated exit they must go via Z, since any occupied offer
combines with the claim for at most seven. At the other two
exits they use the designated direct gateways by price seven.
Indeed a second direct exit would match another donor through
a different gateway. Split two donors of one doubled column
to Z and the other doubled column as in five_claim.md.

With no isolation all three exits are used and each has a
designated direct gateway. As in prism_broad.md every ordinary
singleton's direct gateway has only its chosen exit. Its two
horizontal alternatives must therefore reach two distinct
other gateways among the designated ones and Z. Any other
occupied gateway combines with a direct offer there for seven.
The Z-only donor has alternatives to two distinct designated
gateways. These descriptions require no agreement at Z.

Up to relabeling the ordinary offers have profile A,A,B,B,C
or A,A,B,C,BC. Run python3 -B prism_three_exits.py. It checks
all 729 and 243 independent alternative lists respectively.
In each there are two tokens with horizontal routes to distinct
gateways such that at least one token has both destinations
among its alternatives. If the indicated relays coincide, the
other token uses this shared relay to the first token's
destination, and the flexible token uses its own other relay.
Thus the two transit spares are distinct. All remaining tokens
make direct offers. As usual original pairs may be dispatched
before transits. Either two ordinary gateways each receive
three, or Z receives two, an ordinary gateway three and another
ordinary gateway one. In the second case Z matches this last
ordinary output. Both patterns give two deliveries.

The finite list check is exact Python. The proof and earlier
dependencies remain informal.
