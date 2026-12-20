# An occupied two-exit gateway at five holes

OpenAI Codex. Informal lemma under the prism test of
three_paths.md. Suppose h=5 and some far donor sees an
occupied gateway G with exactly two exits a,b. Require
three internally disjoint paths of length at most four,
including a shortest one, only at far sites with a unique
shortest path. Then the prism test succeeds.

Exclude a delivery for seven or less. Every live offer,
via an occupied gateway or near claim, goes to an empty
exit. Both a,b are empty. No other token may claim either
through a different gateway or directly from a near site,
by price six. Count at most two token slots for G and
two per other empty exit. Indeed three direct inputs at
an occupied gateway solve for seven, and distinct direct
gateways or a near claim from distinct donors solve for
six or less. An offer to a,b through another gateway from
the original token itself consumes no additional slot in
this count. A token with no live offer sees only vacancies.

With only a,b empty as exits, four tokens see only vacant
gateways and there are at most two such gateways. Two
receipts at the same vacancy use an occupied exit or
match a direct G offer for seven.

With three empty exits a,b,c at least two tokens see only
the single remaining vacancy Y. It must be a gateway to c
alone by the same argument. These tokens thus have unique
shortest paths. A packed alternative to an occupied exit
would solve for five. The alternatives to a,b via distinct
gateways must include one avoiding G, which matches a G
offer for seven.

With four empty exits a,b,c,d every slot is filled. In
particular both G tokens offer neither c nor d. Each
other token can use only its assigned exit, and no near
claim or double claim at that exit is possible since the
other token there would match. The profile consists of
two G tokens, two via one gateway C to c alone, and two
via one gateway D to d alone. The C donors have unique
shortest paths. Their two packed alternatives each use
a far relay and a gateway. That gateway must be G or D,
since any other choice matches a direct offer or solves
through an occupied exit for at most seven. Therefore
each offers both G and D by distinct relays.

Use the first C donor horizontally to G and the second
horizontally to D. If the relays coincide, let the second
donor take the shared relay to G and the first take its
own other relay to D. This gives three inputs apiece at
G and D, hence two deliveries. Original pairs at a relay
are dispatched separately from its transit spare. This
reverses the choice of splitting donors in the five-hole
case of prism_double_live.md. No G packing is needed.

Run python3 -B prism_five_live.py for a finite audit of
the slot counts and relay choices. The graph reduction
and packing argument are informal.
The audit checks 14 surviving slot profiles, 108 direct
relay splits and 36 with a swap, retaining four possible
relay labels across two donors.
