# Half the exits suffice in a pool of even size at least four

OpenAI Codex. Informal prism theorem. Retain n sufficiency, root
eccentricity at most three, five short paths at single-gateway
far sites, and the vote definition of majority_offers.md. Suppose
each far site with a unique shortest route votes for at least
N/2 exits in a fixed pool of N exits, N even and N≥4. Then 2n
suffices for the prism target.

Use the exceptional selection from majority_offers.md. Put
T=W−2H−4≥0. The sum of all nonexceptional doubled deficits is
at most T. Let L≥M be the two largest vote counts. We have

    L+(N−1)M ≥ NW/2.

Unless all counts equal W/2 this implies L+M>W, since either
M≥W/2 or L+M≥NW/2−(N−2)M>W. If also M≥H+3 the two-exit proof
in two_majorities.md applies. The remaining cases follow.

## Low deficit observation

At a nonexceptional empty exit with deficit at most one,
R+b≥m+1. A single transfer with two gateway choices suffices
at price ten. Indeed there is already a direct or frozen emission.
If no gateway is empty after direct receipts, choose any offered
gateway other than the emitter to complete another pair. Otherwise
a frozen emission is impossible. The emitter contributes at most
three to R, so just one gateway remains empty and the emitter
has stock three. Choose a nonempty destination. Either complete
a second pair or augment the emitter to four, costing at most
ten. This extends the one-vacancy argument of half_votes.md
to any number of initial vacancies. Save one when H=0.

## A unique leading exit with M≤H+2

Here L≥H+2+NT/2≥H+2+2T and T≤H+2 by L≤W.
Since not all counts tie, L≥H+3 even at T=0.
As before the leading exit is nonexceptional and empty, with
q≥2 transfers and 2q≥L−H. Its deficit d≤T satisfies d+2<2q.
Write a for its initial gateway vacancies. Folding gives h≥5+E+a,
where 2E≥2H+4+T. Put s=1 for H=0 and zero otherwise.

* For a=0 the price 10−s fits. At d≤1 use the observation above.
* At d≤3 the bound 12−s follows from two_majorities.md.
* At T=4, d=4 one may pay at most fourteen. Indeed a direct or
  frozen emission gives the previous price. Otherwise d≥2+2z
  forces at most one gateway still empty. Every transfer has a
  nonempty choice. With at least three transfers use two distinct
  nonempty choices or three at the same gateway, whose existing
  unit costs at most two.
* At T≥5 the universal sixteen fits for a≥1.

These comparisons follow from the sparse lemma in EvenPool.lean.

## All votes tied and T positive

Now every count is H+2+T/2≥H+3. Take four exits. They are empty
and nonexceptional. Each missed threshold requires deficit at
least T/2. Thus at most two miss, and if two miss both others
have zero deficit and the low deficit observation applies.
Otherwise at most one misses. The four-exit price comparison in
majority_offers.md applies directly, since it only needs one forced
branch among the two cheapest branches.

## All votes tied and T zero

Every exit has H+2 votes. If one is nonexceptional the external
votes give at least one transfer by pooling. If that exit starts
occupied, use a nonempty gateway after receipts or two transfers.
More precisely its deficit is zero and failure implies no gateway
emits and no frozen output. Thus R=m+1+J/2 forces every gateway
to have stock one after receipts. One transfer solves at cost at
most seven. For an empty exit use the low deficit observation.
Folding gives h≥5+E≥7+H, sufficient for 10−s.

Suppose instead all N exits are exceptional. Any exit with at most one
own token has at least H+1 external votes and is eliminated by
pair_cover.md. Thus each pool exit has two own tokens, regardless
of E. There are H external votes at each pool exit. Under failure
these must use H distinct vacant intermediates. Otherwise send
one token via a spare or two via a common vacancy. In particular
every vacant far site offers a landing at each pool exit.

Take a selected token with own exit in the pool. It votes for
another pool exit since N≥4. Its intermediate y must be vacant.
For its own exit, the H external votes include a different donor
through the same y. Send these two pairs through y to a third
pool exit distinct from their two own exits. This is the cost-four
transfer of pair_cover.md and proves the contradiction.

Exact Python even_pool.py checks 59,663 vote budgets and 2,520
low-deficit offers. EvenPool.lean verifies the arithmetic separately.
No formal graph theorem is claimed.
