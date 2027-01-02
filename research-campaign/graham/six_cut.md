# No exceptional exit is accessible on spares

OpenAI Codex. Informal continuation of six_target.md. Write w for
the single ordinary donor, b for its gateway and B for its exit.
Write c,d for w's intermediates to g2,g1 respectively. They differ.
Let O consist of all initially occupied vertices. All seven tokens
lie in one component U of O since they can reach b through O.

## The root cannot border U

Fix one group-one donor and one group-two donor with intermediates
h,k respectively to the opposite emitter. Along a path from w to
the root through O, take the last occurrence m of c,d,h,k.
If none occurs, send w along the path, and the group-one donor
through h to g2 alongside three direct receipts. Otherwise:

* For m=h different from c send the group-one donor through m
  along the suffix and w via c to g2 with three direct receipts.
* For m=k different from d exchange the roles.
* Otherwise m is c or d and differs from h or k. Send w via m
  along the suffix and use that different intermediate to complete
  the corresponding emitter.

In every case only the indicated relay spares are needed and all
source pairs can leave before transit. The cases are exhaustive
by SixCut.lean. Hence r does not border U.

## A necessary separator

Suppose e1 borders U. Choose any group-one token x and its
intermediate h to g2. Both x and w reach e1 through U, and can
send a receipt to g2 through h and c respectively. If we can send
one to each destination using distinct transit sites, combine the
arrival at e1 with the two remaining group-one tokens through g1,
and the receipt at g2 with its three direct tokens. This solves.

Use the integral flow model of twin_bypass.md with two unit source
injections after transit, unit transit at every site of U, edges
of capacity two, and one unit sink arc for each of e1,g2. Neither
one injection nor one sink arc can cut the network. Hence failure
requires one transit site cutting both sources from both sinks.
The paths via h and c force that site to be h=c. In particular
this holds for every group-one donor. After deleting c they all
still reach b since their other intermediates differ from c.
Let K be the component of w in O minus c. Neither e1 nor g2 borders K.

If e2 also borders U, the symmetric cut is d. Take a path from w
to e1 via the edge to c and then a simple suffix avoiding w.
Such a suffix exists by cutting a simple w-path at c. Likewise
use d toward e2. Neither suffix uses the other's cut, and they
are disjoint. Otherwise w could start via the opposite cut and
switch suffixes to avoid the required cut. Send one group-one
token through c and one group-two token through d along the
suffixes. Two direct tokens remain in each group, solving.
Thus e2 cannot border U either.

## Moving the hole from g2 to c

Reserve the three group-two tokens, w's pair and c's spare for
one delivery through g2. What remains has n−1 pebbles, with
the three group-one pairs in K and all other occupied sites
single. Add one pebble at g2. This base configuration solves
by n sufficiency. Its solution must need the added pebble or
the reserved delivery would finish the prism.

The only possible boundary sites of K are c,g1,B, all empty.
Trace the binary ancestry of one delivery, stopping each branch
at an initial pair or a spare. Initial pairs and spares can be
assigned this way by spending the initial pairs first at their
sites. A unary step consumes one spare and one incoming unit.
A binary join consumes two incoming units. With three initial
pairs at most two binary joins are possible. Every move out of
an initially vacant site requires a join.

Some ancestral path must use the added spare at g2. Reaching
it requires a first join at c or g1, since a path through B
could already finish at the root before using g2. There is at
most one further join. If it occurs then its other input must
come along a unary path from K. If the path after g2 reaches
a vacant site before r, this must therefore be the site of
that last join and must border K. If it reaches no vacant
site, its suffix to r cannot enter K since r does not border U.
A last join at c cannot reach r by occupied sites since c is
in U. A last join at g1 would give an occupied suffix from g1
to r. That itself solves twice in the original configuration:
send two group-one pairs to g1 for the suffix and w via c to
g2 alongside its three direct receipts. Such a suffix cannot
use c since r does not border U. The added spare at g2 was
already used earlier and cannot recur on that suffix. The
only remaining possible hole on the path after g2 is B.
Consequently from g2 there is a suffix to B or r through
occupied sites outside K. Entering K from g2 before the first
hole would put a neighbor of g2 in K, which is excluded.

Use just this suffix from g2. It avoids K,c,g1 and the other
holes. Send two group-two tokens to g2 and follow it. If the
remaining group-two donor's relay k to g1 is off the suffix,
send that token through k with the three direct group-one
receipts. Use w directly with b's spare to supply B if needed.
Otherwise this last donor must reach b via c. Indeed if its
relay to b differed from c the donor would be in K and k
would be in K or equal c. Send this donor through c to b,
and w through d to g1 with the three direct receipts. Here d
belongs to K since d≠c. This again delivers twice.

Hence neither exceptional exit borders U. Only B can do so.
The graph argument, particularly the boundary trace, needs
independent audit. Exact six_cut.py checks 552 last-site cases
and two crossing budgets. SixCut.lean proves just the indicated
finite logical and arithmetic implications.
