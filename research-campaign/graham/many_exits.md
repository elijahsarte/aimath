# The largest vacant exit counts without an exit width bound

OpenAI Codex. Informal continuation of two_exit_width.md. Assume
two gateways for every far site. The adaptive bound of
gateway_capacity.md uses K=0 automatically, so h≥6 is settled.
We address h=4 with three empty exits and h=5 with at least three.

## No vacant nonexit apart from the root

As in last_gateway.md choose two gateways per far token and assign
each gateway a fixed exit throughout. All chosen exits are vacant
and unclaimed since five pebbles suffice otherwise. The j near
tokens claim distinct vacant exits. A token whose two gateways
reach the same exit isolates that exit. Another token offering it
could choose a different gateway from one of the two, solving for
six. Remove these q tokens and their exits. With b=h−1 exits this
leaves m=b−j−q available exits and m+2 tokens, each using two
distinct exits. Necessarily m≥2. On each exit represented in at
least two rows all offers there use the same gateway.

At h=5 a triple through one gateway solves for seven. Thus the
2(m+2) offers cannot fit. At h=4 either j=q=0 and two_routes.md
applies to the selected matchings, or j+q=1. With j=1 apply
near_exit.md. The last-gateway argument and the separation used
there need only the indicated matchings at the present far tokens.

## One isolated double offer at four holes

For q=1 write y for that token's source, c,d for its gateways
and e for its exit. The other four tokens all use the same
gateways a,b to f,g. The chosen gateways are distinct by their
fixed assignments. A price-seven packet through a forces B=D and
T binary with six holes including r,f,g. At least one of y,c,d,e
is a T hole or y can transfer and solve along its T path.

From a regular source x take the bypass for {a,b,e,f,g}. If
it avoids all five, use the B path and three tokens through a.
If its sole site is a or b, start the suffix with one token
through that gateway and use the other three through the other
gateway. Otherwise follow it until the first exit. If it encounters
c or d before then, stop at the first such gateway and send to e.
Combine with the token at y via the other gateway. If e is reached
without c,d, use either gateway for y. In both cases three tokens
through a solve again.

It must therefore reach f or g with predecessor u outside the four
gateways. This site is not y, by distance. A T spare at u solves
by transfer there and three other tokens via the corresponding
gateway to that exit in B. Consequently u is vacant in T. If a
regular source x is occupied in T, a,b must both be vacant since
three other tokens can send two to either exit. This exceeds six
holes. Thus every regular source is vacant. They cannot include y,
since then one could use its direct route via c and the exceptional
token via d. There is room for only one regular source x and a,b
are T occupied.

The path prefix from x to u may encounter y. In that event use
the prefix to y in B and then c to e, pairing with the exceptional
token via d. The spare at y is separate from its token. Thus
all interior sites of the prefix are occupied in T. Transfer two
tokens at x to reach u in T. Another goes along the B prefix and
transfers at u. Send one from u to the exit and use the last
regular token via its gateway to transfer at that gateway and reach
the same exit in T. This finishes as in near_exit.md.

## Five holes and three exits

There is just one vacant nonexit w besides r. Every far token has
a live gateway (occupied in D). Live offers reach only vacant
unclaimed exits. Each of these exits has at most two offering
tokens, using a common gateway if there are two. Thus 6−j≤2(3−j)
forces j=0 and equality. Every row offers exactly one live exit
and only one live gateway, since another live gateway to that
exit could pair with the other row. Every row therefore uses w.
If w reaches an occupied exit, two tokens there solve for five.
Otherwise send one token via a live gateway to an exit reached
by w and two others via w to that same exit. Seven suffice.

ManyExits.lean verifies the counting and hole inequalities only.
