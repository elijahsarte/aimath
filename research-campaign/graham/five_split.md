# A vacant gateway to an empty exit, with six live donors

OpenAI Codex. Informal subcase of five_isolated.md with nonroot
holes at exits a,b,c and gateway Z leading to c. Suppose all six
tokens are far and each directly sees an occupied gateway.
As usual exclude price seven.

Each exit supports at most two donors through occupied gateways.
Two different occupied gateways for different donors there cost
six, and three donors through one cost seven. Thus each exit
has two donors using a common gateway A,B,C respectively, without
overlap between groups or a second occupied choice. A donor
seeing Z in group A or B cannot coexist with one seeing Z in
group C. They could send two to Z, while the other C donor uses
C and its spare, delivering two to c for seven.

If neither C donor sees Z, both have a single gateway. Their
two packed alternatives through far relays must use A and B,
since the exits differ from c and any other occupied gateway
there combines with a direct donor for seven. Send one donor
to A and one to B. If the selected relays coincide, use that
relay for B from the first donor and the second donor's other
relay for A. This works because a shared site inherits both
outgoing edges. Now A and B each receive three including their
own two donors, giving two deliveries as in five_network.md.

Otherwise both A donors are singletons. Each has packed
alternatives to B and to one of C,Z. Send the first to its
second choice and the second to B. In a collision let the
second use the shared site for the first donor's second choice
and the first use its own B relay. B now has three receipts.
For choice C send both C donors directly to C. For choice Z
send one capable C donor to Z and the other to C. Z receives
two and C receives one plus its spare, enough for the second
delivery. In every case spend original pairs before relays.
All far sites have spares, including sites that are donors.

The same split works if two donors see only Z and four others
directly see A,A,B,B respectively. Each Z singleton has packed
alternatives to A and B under price exclusion. No claim here
about other profiles with missing live offers.

Run python3 -B five_split.py for all 28 labeled target and relay
partition cases, including four with both cross coincidences.
Only the relay assertion is machine checked.
