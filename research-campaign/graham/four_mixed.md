# Closing the remaining mixed profiles with four holes

OpenAI Codex. Informal graph argument with exact profile
enumeration. Continue four_balanced.md. At h=4 suppose the
three nonroot D holes are exits a,b,c. All five tokens are
far. There is at least one singleton and one donor with
multiple gateways, with no two gateways to the same exit
at any donor. The maximum number of direct offers in a
column is three. By price six, direct offers in any one
column use a single gateway. Write A,B,C for the three
possible direct gateways and also use these letters to
describe donor types. For instance AB sees exactly A,B.
As before the triple gives price seven and T is binary
with six holes including r. Every singleton has horizontal
packed offers to both other exits via distinct far relays.

## Count reverse routes as additional horizontal offers

For a selected exit j, count d direct offers and h horizontal
offers from singleton donors not seeing j. A remaining token
offering neither kind has exactly the two other gateways.
Use up to one such token per distinct singleton column outside
j. For example at j=c send an AB token through A back to
an A singleton site X, then to the far relay on its packed
c route. This adds a horizontal input. The A and X spares
are intact. A simultaneous second reversal via B uses distinct
spares. Neither singleton site can equal a relay to c, since
it does not see a gateway to c. All donor injections are
separate from spares and can be dispatched first.

Let m be the number of additional inputs, the minimum of
the two counts just described. By grouping inputs at relays
and rounding up after halving, there are at least

    d + ceil((h+m)/2)

gateway receipts. Each relay can use one of its outgoing
edges for all its inputs. If one relay to j has already used
its spare, replace the ceiling by a floor. Three receipts
at gateways to one exit always give at least two arrivals
there in D, even when they use different gateways. The
symbol h in this formula only counts horizontal offers.

## One additional reverse route

For A,A,BC,BC,BC the rule alone gives only two receipts
to A. At least one singleton has a packed horizontal offer
using B or C. Otherwise pick a b relay for the first and
a c relay for the second. If these coincide, use that relay
for c from the first and the other singleton's distinct b
relay for b. Both routes still use gateways different from
the direct ones. Match them with two BC donors for two
deliveries in D. Thus in a failure a matching packed route
exists, say X,R,B,b. Use any BC token via B,R,X back to A,
erasing loops. The two A tokens and this receipt give a
D pair at a. This remains true after removing any BC token.

## Screening by the two remaining holes

The exact program four_mixed.py generates all five-element
multisets of the seven nonempty gateway subsets meeting the
assumptions above. Permuting the three column names leaves
22 profiles. The receipt rule and the extra reverse case
give D pairs at a,b,c for every profile. Thus a,b,c are T
holes. Two T holes remain. For each, label a gateway by
the negative of its exit bit (a,b,c have bits 1,2,4).
A far donor site has its positive type mask. Use 7 also
for every other far site, allowing any relay role. Use
zero for any site not covered, including other exits.
This gives 66 unordered label pairs with repetition.

For each profile apply these necessary conditions.

* If removing one token preserves D pairs at all three exits
  by the above tests, and it shares a direct gateway with
  another token, its source is a T hole. This is the five-mark
  bypass of four_triangle.md. For a sole extra hole duplicate
  the prefix in D by going via the shared gateway back to the
  chosen source, erasing loops. The source spare is independent
  of the original pair. The condition holds for every token
  of that type even at different sites.
* For a direct offer whose removal preserves a D pair at its
  exit, either its gateway or its source must be a T hole.
  Otherwise transfer vertically at the source.
* For a horizontal offer whose removal preserves a D pair
  at its exit even with one depleted relay, its relay or
  gateway must be a T hole. Otherwise transfer at the relay
  using its D spare and continue in T. A far hole serving
  as this relay must have a label containing the exit bit.

For each restriction only the presence of a possible label
is tested. Thus the screen may retain incompatible choices.
Of the 22 profiles, 16 fail for all label pairs. Six need
further arguments.

## Five profiles with forced BC holes

These six include exactly five with at least two A singleton
tokens and at least two BC tokens. The program checks three
facts for each of the five.

1. Every BC token is forced onto a T hole by the bypass test.
2. The depleted relay test applies to both packed routes
   from any A singleton to b and c.
3. After removing one A singleton, direct a offers plus
   half the number of BC tokens and B singletons combined,
   rounding that half up, give at least three.

For each A singleton X the two packed routes in item 2 need
distinct holes, since the relays are distinct and the gateways
lead to different exits. Thus neither X nor A is a T hole.
Every site of a BC donor must be a relay on one of these
routes, because all such sites are T holes by item 1. In
particular each BC donor is adjacent to X.

Transfer one A singleton vertically to reach a via A in T.
Send all BC tokens in D directly to this X and on to A,
using the untouched D spare at X. Send any B singleton along
its horizontal a route, counting its input together with
the others if its relay is X. Together with the remaining
direct offers this gives a D pair at a by item 3. Transfer
it for the second arrival.

## A,A,B,B,AB

The remaining label pair is −1,−2. In fact A and B themselves
are empty in T by the direct tests, since all sources have
T spares. Place three pairs from A,A,B in the base with
singles off r,a,b,c,A,B. At mass n take acyclic ancestry of
the first pair on an exit as in transit_cut.md.

For an exit occupied in D use the path in T after transferring
at its origin if the path avoids A,B. Otherwise start the
suffix at the last of A,B, transferring twice there with
the three direct offers including AB and the D spare. For
a or b one of the two arrivals uses only one starting pair,
so its path has no internal base holes. Transfer vertically
at that donor and follow the path in T. The other four tokens
still supply a D pair at the chosen exit by the receipt rule,
as checked by the program. Finally for c replay the base pair
in D and transfer it. The reserved B token transfers at its
source and uses its horizontal c route in T, since all far
sites and c gateways have T spares.

Run python3 -B four_mixed.py. The test covers 1452 profile
and label comparisons and 66 final relay assignments. The
routing arguments and the finite search are outside Lean.
Together with four_balanced.md, the singleton-only results
and four_almost.md this treats all h=4 three-empty-exit cases
with a singleton under the specified packed-route assumptions.
