# A pairwise condition for shared empty intermediates

OpenAI Codex. Informal prism theorem. Assume n suffices on an
n-vertex graph, r has eccentricity at most three, and each far
vertex with just one gateway has five internally disjoint paths
of length at most four to r. For any two far vertices with unique
shortest paths at **different** exits, require the following in
at least one direction. The first vertex has a far neighbor y
adjacent to some gateway whose only exit is the second vertex's
exit. There is no restriction on reuse of y across pairs.

Then 2n suffices in the prism above r. This also covers the case
of no such pair. Compare folded_detours.md, where a transfer had
to survive the deletion of all H empty far sites.

## Keeping one donor in reserve per empty site

Use the small tests and exceptional branches of detour_capacity.md.
Under failure h≥6 and there is a set X of at least H+2 sources of
selected local tokens at exceptional emitters, with unique shortest
paths at distinct exits. For each empty far site y adjacent to any
member of X mark one such member. Pick two unmarked members of X
and orient them as x,z by the hypothesis. Let y witness the transfer
from x to the branch of z.

If y is occupied use the cost-three transfer from x as in
folded_detours.md. Otherwise the member marked for y is distinct
from both x and z. Send the local tokens of x and that member to
y. This costs four, giving the same transfer with a surcharge of
one. Neither token was used in the test for z by locality.

The destination branch starts its test with a total of three
at the emitter g after direct receipts and one at each other
gateway. Write s for the initial stock at g, either zero or one.
The transfer makes four at g or two at another gateway alongside
at least two at g. Retain the initial spare first. The total
delivery price is at most 9−s with occupied y or 10−s otherwise.

## The surcharge at six or seven holes

For h≥8 this suffices. At h=6 the emitter must start occupied,
since g and its empty exit fold together on the five short paths
from x, as in folded_detours.md. The only cases exceeding h+2
therefore have y empty and either h=6 or h=7 with g empty.

In both cases one of the five short paths from x avoids all
nonroot vacancies except possibly y. Indeed when h=6 only four
others remain. When h=7 one can ignore g because any path using
it also visits its empty exit, which differs from y. This leaves
four effective obstructions again. If a path avoids y too it
solves directly. Otherwise y is the first step, since it lies
at distance three and the path has length at most four. Feed
the same two selected tokens to y, then relay along the occupied
suffix. The price is four plus two spares, at most h+2. Even
without the destination branch's test this gives the contradiction.

PairCover.lean verifies the abstract star and uncovered pair lemmas.
pair_cover.py enumerates 86,367 donor and exit mask pairs through
eight branches. The packet argument and prism reduction are informal.
