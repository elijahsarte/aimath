# Five internal sites suffice for the prism test at order mass

OpenAI Codex. Informal theorem. The width criterion of path_width.md
holds with k+d≥5, retaining k,d≥2. Thus the only missing case with
two disjoint shortest paths has exactly two gateways and two exits.
As before n must suffice in the base graph, the root eccentricity
is at most three, and the conclusion is sufficiency of 2n at this
prism target.

Follow three_paths.md with the full gateway-to-exit incidence of
each far pair as its row. Use B for the opposite layer, T for the
target layer and D≤B for the minimal odd test with h holes. Failure
means no packet solving once for h+2 or less and no double delivery
from D. A packet of price h+3 forces B=D, and T binary with exactly
h+2 holes by reverse compression and mass, taking total mass exactly
2n. The root is empty in T.

The arguments at h=1,2 and h≥6 are unchanged. In particular
PathWidth.two_sources applies with total width five. For h=3,4,5
keep j,b,H,F from path_width.md. Thus H=h−1−b and F=h+1−j.
We have b≥2. A gateway that can reach an occupied exit must be
empty and cannot occur in two rows. A live offer means an occupied
gateway leading to an exit. Such exits must be empty and unclaimed.

**Bypass fact.** For a far source x and any set Z of at most five
other nonroot sites there is a simple path to r using at most one
site of Z. Otherwise apply HoleWeights.hole_cut to Z plus the root
with q=3 and weights as in two_path_cut.md. This forces more than
six holes, impossible. We count only internal sites on the path.

## Five holes

No exit has live offers from three rows since seven pebbles would
suffice. At b=4 there are at least 2F live offers counted by row
and exit, too many. At b=2 a row without live offers uses both
vacant gateways and has d≥3 because k=2. Thus one of those vacant
gateways reaches an occupied exit, preventing a second such row.
But F−1>2(2−j). At b=3 each row has at least one live offer, so
F≤2(3−j), forcing j=0 and exactly one live exit per row. The six
rows must all use the sole vacant gateway to reach any additional
exit. Choose a row and one of its additional exits. Two other rows
have live offers to that exit. Use the chosen row and any second
row to send two to the vacant gateway. It sends one to that exit.
Reserve a third row with a live offer there to send a second for
total cost seven.

## Three holes

Here b=2 and all gateways are occupied. All four rows are far, with
both exits and at least three gateways each. A six-pebble packet always exists
since one row offers two gateways at some exit and another row can
use that exit by a different gateway. Thus B=D and T has five holes. Both exits in T must be vacant.
Indeed any three rows can send two to a chosen B exit, via two
distinct gateways or three incoming pairs at one gateway. A vertical
move then exploits any T spare at that exit.

If the union has at least four gateways, Hall gives four distinct
representatives since each row has at least three. Choose a reachable
exit at each. Even counts give two deliveries. Otherwise three
representatives use the same exit. Their three T gateways must all
be vacant. To see this, the other two can send two to the common
B exit, hence one vertically. At the selected gateway one incoming
pair combines with its spare to transfer vertically. A T spare there
would give the second pebble at the T exit. This forces six holes
including the root and both exits, impossible.

Otherwise every row uses the same three gateways. Two can reach
a common exit. Their T copies are vacant, since for either one,
three pairs via the other and one via itself reproduce the previous
vertical construction. These five forced holes exhaust T. Choose a
source x and use the bypass fact with the four nonroot T holes.
Transfer a pair to T at x and follow the occupied path if no hole
occurs. At a sole gateway hole instead send all four pairs to that
gateway in B and transfer two vertically, following the suffix in T.
At a sole exit hole use the occupied prefix in T after transferring
one pair at x. The three remaining B pairs can send two to that exit
in B and hence one vertically. The T suffix starts with two there.

## Four holes

If b=3 all gateways are occupied. A row with d=2 has a doubled
offer at some exit, since k≥3. It cannot coexist with a row of
d=3 since that row offers every exit, giving price six. Nor can all
rows have d=2 since F>3−j. Thus every row reaches all three exits,
and j=0. For each exit the only possible gateway is common to all
five rows, else six suffice. There are two or three distinct such
gateways.

If b=2 there is one vacant nonexit site f. At most one row has d>2,
and in that event f reaches an occupied exit and cannot occur in the
others. Each other row then has a doubled live offer, impossible
since F−1>2−j. Thus d=2 throughout and every row has at least two
occupied gateways. No row can double an offer. Otherwise every
other row would be confined to the other exit with two or more
occupied gateways, again solving for six. Hence j=0 and the same
two distinct occupied gateways serve the two exits across all five
rows. Every row also uses f, which can reach an exit.

In both cases three pairs via one common occupied gateway give
price seven. Thus T has six holes. All exits just used and all their
common occupied gateways have vacant T copies, since five incoming
pairs plus a spare at a gateway can transfer three vertically.
If b=3 and there are three gateways this is already impossible.

For b=2, if f is occupied in T and any source has a T spare, send
four B pairs to f and transfer two vertically. Transfer the fifth
pair at the selected source and send one to f in T. With its spare
there are now four, enough to solve. Consequently if f is occupied
in T then all sources equal the unique sixth T hole.

In all remaining cases take Z to be the exits, common occupied
gateways and (for b=2) f. Its size is five. For a source x choose
a bypass. All nonroot T holes belong to Z except possibly x itself.
If no Z site occurs, transfer two pairs at x and follow the occupied
path in T. If the sole site is a gateway (including f), all five
pairs can reach it and send at least two vertically to start the
T suffix. Finally if it is an exit, send one pair along the occupied
prefix in B. A second pair via its common occupied gateway gives
two there. The other three pairs use a different occupied gateway
and a different exit for the second delivery. This proves the claim.

width_five.py tests four-row matchings and the five-row common
gateway conclusion on finite subfamilies. It also checks scalar
vertical costs. These checks do not formalize the graph proof.
