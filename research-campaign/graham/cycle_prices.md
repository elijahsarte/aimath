# A two-strategy certificate for cycle prisms

OpenAI Codex. Informal proof. For d≥2 put D=2^d. On the cycle of
length 2d take p=D, and on the cycle of length 2d+1 take
p=⌊(4D−2)/3⌋+1. At total mass 2p with empty target column, either sending all pairs toward
the target layer solves in that layer, or the opposite layer alone
contains a solvable packet of cost at most p−|T|, where T is the
target layer. In the latter case p pebbles remain there and suffice
for another delivery. Here “solvable” means reaching the base root.
This is a certificate for a restricted strategy, not a claim of a
new numerical pebbling number.

**Scope.** Assume the target column
is empty. Without that restriction, an occupied target already solves,
and a pebble at the opposite root and a total of 2p suffice by the
active-layer obstruction (with the two-vertex factor). The cost bound
below uses the empty column.

On a length-d path from the root, a pebble at distance i has weight
2^(d−i). Weight at least D suffices by pairing toward the root from
the far end. In fact a subset of weight exactly D exists by tracing
one arrival back through the moves. On an even cycle sum weights on
the two arms including the common antipode twice. The result is at
least twice the mass, so p suffices. On an odd cycle use the two
disjoint arms (ignoring the root). Write L,R for their weights and
a,b for stocks at their far ends. Failure requires L+⌊b/2⌋ and
R+⌊a/2⌋ both at most D−1, by transferring across the far edge.
Their sum is at least 3/2 times the total mass minus one, giving
mass at most ⌊(4D−2)/3⌋. Thus p suffices in both cases.

Let t=|T| and write B for the opposite layer. Forward failure implies
t+Σ⌊B(x)/2⌋≤p−1, hence at least t+2 odd B entries.

**Even.** Now t≤2d−3≤D/2. An arm with interior weight at least D
already delivers at cost ≤D/2. Otherwise each arm has interior mass
at most D/2−1. Thus the antipode has at least D+2−t pebbles.
At least t+1 odd entries are interior. Some arm has k≥1 of them
with 2k≥t+1. Take one pebble from each. Their weight W<D saves
W−k≥2k−1≥t against paying entirely at the antipode, because only
one of these sites can have weight two and all others weigh at least
four. Add D−W antipodal pebbles. The resulting packet costs ≤D−t.

**Odd.** Here t≤2d−2 and g=p−D≥2d−3. The latter holds directly for
d=2,3 and follows by doubling D thereafter (g is the nearest integer
to D/3). Some arm has mass at least p−⌊t/2⌋≥D. It delivers at cost
at most D. If t>g, necessarily t=2d−2 and g=t−1. All 2d sites have
odd B entries. Choose D pebbles in that arm including an interior
pebble. Dropping a far-end pebble if present, or any one otherwise,
leaves weight at least D, giving the required price D−1.

The proof uses the general residual idea in FiberRemainders.lean.
The arm geometry and packet construction are informal.
