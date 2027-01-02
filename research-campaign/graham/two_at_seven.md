# Two alternatives at seven holes

OpenAI Codex. Informal prism reduction under the hypotheses of
two_at_eight.md. At h=7 one can deliver for nine or deliver twice.
Assume neither. Use seven_holes.md with two alternatives. Let L count
initially empty exceptional emitters. Each row needs two holes outside
the root, exceptional exits and those L emitters. This includes returns
to the own exit by four_packing.md. Thus E+L≤4 and H+2≤E. Distinct
exceptional donors from different exits have disjoint occupied far
neighborhoods when L≤1, by landing at the initially occupied emitter.
This holds for any choice of local emitter receipts.

Call an ordinary exit good if d≤1. With an empty exit, goodness implies
a prior output since R+b≥m+1. With an occupied exit all single-exit
gateways then have one unit. At a good empty exit two external offers
through occupied gateways solve for nine by seven_holes.md. In fact
both offered gateways must start vacant for failure. If one starts
occupied and emits on its own, a transfer makes four at stock three,
or two transfers do so at stock two. At stock two with a different
second gateway, the latter needs a unit. If it has none then R+b≤m
unless the emitter contributes three, impossible at stock two.
If the occupied gateway does not emit, combine its transfer with
the prior output. These arguments include frozen emitters, where
a block and goodness require all ordinary gateways to have one unit.

## E=2

Every ordinary deficit, Z, S and H vanish. Every offer ends at an
ordinary empty exit by seven_holes.md. If L≤1, let t be the number
of shared exits. There are 4−t proposed exits and at least t vacant
gateways (distinct on the first row). Thus L=0 and exactly these
holes occur. A shared exit must use the same vacant gateway on both
offers. Indeed at zero deficit a multi-exit nonemitter with one unit
would combine with the prior output for nine, and frozen emitters
have stock three. For single-exit gateways each shared exit therefore
has just one vacancy. Both offers hit it.

After one transfer to any proposed exit the test is tight as in
ten_branches.md since a delivery with one transfer costs at most
nine. At a shared exit the vacant gateway must be the augmented
emitter. Otherwise two transfers there cost six and the initially
occupied emitter supplies the other output for three. At an unshared
exit all gateways start occupied so the offered gateway is also the
augmented emitter.

Choose the new local donor w of ten_branches.md at a shared exit if
possible, otherwise at any proposed exit. Its alternatives again end
at proposed exits, since these exhaust the ordinary empty exits.
Its occupied far neighborhood is disjoint from both exceptional
donors' by cross transfer to their initially occupied emitters.
It cannot reach an unshared exit externally by the two-offer test.
A return to its own exit diverts w, leaving two units including the
parent transfer for at most five. The different gateway is occupied
and supplies the other output for four. At most one other shared
exit remains, insufficient for two alternatives.

If L=2 there are just two ordinary empty exits, all other gateways
outside the exceptional emitters occupied. Take w as before after
one transfer. It has to offer its own exit. If the intermediate
coincides with the parent's, redirect the parent to that different
gateway instead, combining with the original output. Otherwise use
both transfers as above. No separation of the exceptional donors
is needed here.

## E=3 or 4

For E=4 every row uses both remaining holes. A common far vacancy
is impossible. Send two donors there and relay along one of the
paths. Its gateway and any ordinary destination exit are occupied.
For an exceptional destination choose two external donors and use
the original emitter, costing at most nine as in seven_holes.md.
A common gateway vacancy is likewise impossible by two transfers
and an exit spare or an exceptional output costing three. Thus
there are two ordinary empty exits, each receiving four offers.
Neither is good. Charge forces both deficits two and no exceptional
shared receipts (retain their J in the doubled charge).

For E=3 the total ordinary deficit plus 2(H+Z+S) is at most two.
Consider first H=1. Each row still offers an ordinary empty exit
through an occupied intermediate since Z=S=0 and every exit is
good or exceptional. There are at most two such exits. With two
there is no remaining gateway vacancy, contradicting a shared offer.
With one, all three rows use the far vacancy for the other path.
This other path ends elsewhere. If L=1 use the path of the donor
with initially empty emitter. Its gateway is occupied and a return
to its own exit via that gateway costs at most 4+1+4 using the two
external donors. Other exceptional destinations have occupied
emitters. If L=0 even a vacant nonemitting gateway has a unit at
cost two, giving at most 4+2+3. Landing on an occupied exceptional
emitter costs at most 4+5. Ordinary occupied exits are easier.

If Z=1 all ordinary exits are good. At most one donor can offer
the empty multi-exit gateway. Two transfers would give an output
for six. An occupied exit or initially occupied exceptional emitter
then solves, even if one donor was diverted. Otherwise among its
at least two exits is an ordinary empty exit. All ordinary gateways
there start occupied if L=1 or if two ordinary exits are empty,
by the hole count. A prior output then costs three. Removing at
most one donor leaves two rows requiring two ordinary empty exits
each, with no remaining gateway vacancy available to those rows.
This contradicts the good-exit test.

Now H=Z=0. Exceptional destinations solve immediately, including
via a nonemitter with a direct receipt. There is at most one bad
ordinary exit (d≥2). If occupied it can receive at most one offer.
Indeed the offered gateway must have no unit, so d≥2 per such
gateway by R, and two transfers to the same one solve. Write k
for the number of ordinary empty exits. In each row each repeated
good exit needs its own gateway vacancy, as does an occupied bad
exit. There are at most 3−k such vacancies. For k=3 at most one
column can repeat, giving at most five offers. For k≤1 two choices
per row are impossible. For k=2 with no bad empty exit, a row
offering an occupied bad exit leaves two rows using both good
exits, requiring two vacancies. Without that row the same holds.
Thus both empty exits occur in every row, one bad and one good,
with just one vacancy used at the repeated good exit. L=S=0.
The bad exit uses all available deficit, so again all exceptional
emitter receipts are local.

## Simultaneous deliveries

In both surviving patterns every choice of one local receipt per
exceptional emitter has to offer the two indicated exits. In the
three-emitter pattern the vacant gateway is single-exit since
Z=S=0 and a frozen nonemitter combines with the prior output for
nine. The good branch needs two direct receipts at this vacancy.
Otherwise its prior output costs three at another occupied gateway
and two transfers to the vacancy suffice. In either pattern each
column with occupied gateways uses a fixed gateway since different
choices across two donors solve for eight. This fixes the gateway
also for every other choice of local receipt by comparison with
another branch. The two column gateways are distinct.

Take two original local receipts at each of three exceptional
emitters. Within each pair send one to each column via distinct
intermediates. If both opposite assignments collide, their two
intermediates are swapped, so each intermediate reaches both
gateways and the assignment can be made directly. Across branches
separation guarantees no conflict. Each occupied column gateway
now has four units. The vacant one if present has its two direct
receipts and three transfers. The direct receipts use neither
exceptional pairs nor relay spares. Two deliveries follow.

TwoAtSeven.lean proves width, sharing and saturation arithmetic.
Exact two_at_seven.py checks the 4,158 prior price cases, 355
incidence arrays and 12 intermediate patterns. The graph argument
is informal and awaits independent audit.
