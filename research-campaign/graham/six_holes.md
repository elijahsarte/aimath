# Three alternatives at six holes

OpenAI Codex. Informal result under the three-alternative
hypotheses of eight_holes.md. At h=6 there is a delivery for
at most eight. This argument needs no separation of donors.

Use the adaptive tests. In failure, fix a local token at an
exceptional emitter g with exit e. On each alternative x,y,a,f,r
there is a hole outside the root and all E exceptional exits.
Indeed if y and a are occupied, any ordinary occupied exit solves
immediately. At another exceptional exit, landing on its emitter
when initially occupied gives four units for at most 5+3.
Landing at a different occupied gateway gives an output for
four alongside an original output for at most four. The donor
is external to this test. The three additional holes are distinct
and exclude g since every alternative uses a different gateway.

Therefore 1+E+3≤6 with an additional hole if g starts empty.
Since E≥2+H we have E=2, H=0, and neither exceptional emitter
starts empty. All doubled deficits and all frozen losses vanish.
Every multi-exit gateway has a unit after freezing, and any
frozen emitter has stock three.

## Locating the three remaining holes

The alternatives cannot land at an exceptional exit. Even if
the proposed gateway there is initially empty it has a unit
after receipts (ordinary nonemitter or frozen nonemitter).
The output costs at most five and the initial emitter now
supplies an output for three. An occupied ordinary exit is
also impossible: it has no block or emission and zero deficit,
so every ordinary gateway has one unit after receipts, and
frozen nonemitters also have one.

Thus the three alternatives end at three distinct empty ordinary
exits. Every other site besides the root and five exits starts
occupied. At each of those ordinary exits take the proposed
transfer. There is already an output by zero deficit. If this
is at a different gateway the two outputs cost at most four
each, since every gateway starts occupied. If the proposed
gateway has stock three after receipts, the fourth unit gives
a delivery costing at most eight. This excludes a frozen emitter
too. Hence the proposed gateway is an ordinary emitter starting
with one and receiving exactly one direct token.

## A donor with too few destinations

All other ordinary gateways there have one initial spare and
no receipts. Hence R=m+1, b=0 and zero deficit forces J=0.
The original donor is local and has no multi-exit choice.
If it can be redirected to another gateway at that exit, the
redirected pair and the proposed transfer yield outputs for
three and four. The donor's pair is available even if its site
provides the relay spare. Thus the donor has a unique shortest
path. Its three alternative exits cannot be exceptional or
occupied by the same arguments, since the donor is external
to every other branch test. Only two other empty ordinary
exits exist. This contradiction proves the result.

SixHoles.lean verifies the arithmetic including the width
reduction. Exact six_holes.py checks 135 original-emitter
placements through nine gateways, with just nine tight cases.
The graph argument remains informal.
