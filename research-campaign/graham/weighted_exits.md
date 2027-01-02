# Nonuniform exit weights

OpenAI Codex. Informal prism theorem. Retain n sufficiency, root
eccentricity at most three and the five short paths assumption of
even_pool.md. Give exits nonnegative weights summing to one, each
strictly below one half. Suppose every far site with a unique
shortest route votes for exits of total weight at least one half.
Here it votes for its own exit, and for any exit reached through
a far neighbor offering two distinct gateways having only that
exit. Then 2n suffices at the prism root. The even pool follows
with equal positive weights. An example of nonuniform coverage
uses weights (2,2,1,1,1,1)/8. A source can use both heavy exits,
all four light exits, or one heavy and any two light exits.

## Local cap under failure

Keep the W selected tokens of majority_offers.md, H far vacancies
and E exceptional branches. Let L be an exit's vote count and d
its doubled deficit, defined to be zero for exceptional branches.
We claim

    L ≤ H+2+d.

For exceptional branches this is pair_cover.md with up to two
own votes discarded. Otherwise assume the contrary. There are
q pooled transfers with 2q≥L−H>d+2. Thus q≥2, the exit is empty
and its augmented test forces delivery. These statements use the
occupied-exit and charging arguments of shared_offers.md and
majority_offers.md. If a of its gateways start empty, folding
as in three_majorities.md yields h≥5+E+a. Also 2E≥2H+4+d.

Write s=1 for H=0 and zero otherwise. Each of the following
upper prices applies when the indicated condition holds.

* For a=0 or d≤1 use 10−s from even_pool.md.
* For d≤3 use 12−s from two_majorities.md.
* For a=1 use 13−s from three_majorities.md.
* For d≤5 one can use 14−s. Only d=4,5 needs comment. There
  are at least four transfers. Without a direct or frozen output
  at most one gateway is empty after receipts. Use two distinct
  nonempty choices or three transfers to one nonempty gateway.
  In the latter case prioritize a first transfer when H=0.
* In general use 16−s by tracing.

The budget lemma in WeightedExits.lean shows these prices suffice
except possibly for a=2, d=6, H≤1 and h≥12.

## Two first transfers in the last case

There are L≥H+9 voting tokens assigned to intermediates. No
occupied intermediate y can receive votes from sources in two
distinct exceptional branches. Otherwise a token at x from one
can relay through y and the source z of the other to its marked
emitter, which already receives three units counting its stock.
Use the spare at z independently of its outgoing pairs. The price
is at most 4+6=10. If y is itself a selected source, a single
step into its branch from a different branch works as well.

Similarly an empty intermediate cannot receive votes from three
distinct exceptional branches. Use two donors to fill y, then
relay through the third source to its emitter at price at most
5+6=11. These transfers use only donors external to the destination
test. Hence an occupied intermediate accounts for at most two
votes and an empty one for at most four. There must be at least
two occupied intermediates contributing transfers. Select their
first transfers of price three and any two more of price at most
four. The four together cost at most fourteen.

If a direct or frozen emission exists the earlier price twelve
already suffices. Otherwise at most two gateways are empty after
receipts. If every offer among the four is confined to empty
gateways, all offer both, and we send all four to one. Otherwise
use a nonempty choice for one transfer. If a remaining transfer
has a different nonempty choice, this makes two emissions.
If not, each remaining transfer offers an empty choice. Two of
the three can choose the same empty gateway. In these latter
cases include the direct units in the price: two transfers and
two direct units cost at most twelve, and three transfers plus
one direct unit at most fourteen. This proves the cap.

## Averaging

Let T=W−2H−4. The unweighted sum of deficits is at most T.
Averaging the cap with the exit weights gives

    H+2+T/2 = W/2 ≤ Σ weight(f) L(f) ≤ H+2 + max(weight) T.

Thus T=0 and all positive-weight exits have exactly H+2 votes.
The zero-excess argument of even_pool.md applies: a nonexceptional
one gives a low-deficit delivery. Otherwise each has exactly two
own votes, and its H external votes require distinct empty sites.
There are at least three positive-weight exits, and a source at
one must vote for a second because no single weight reaches half.
The shared empty intermediate then sends two donors to a third
exit as there. This contradiction proves the claim.

Exact Python weighted_exits.py checks 3,917 lists and 66,808
budgets. Lean verifies the arithmetic in WeightedExits.lean only.
The graph theorem remains informal.
