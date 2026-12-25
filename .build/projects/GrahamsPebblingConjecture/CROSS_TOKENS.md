# Minimum two by routing pairs

Informal rooted theorem. Take disjoint layers t,A,B,z with singleton
ends. Join t to all A and z to all B. The bipartite graph on A,B has
minimum degree at least two, with m=|B|≥4. No other edges are needed.
At t both ordinary and odd bounds hold at n=2+|A|+m.

Write a,b for empty sites in A,B. A token is a pair in B which can
send one pebble to either of at least two A neighbors.

## Ordinary

Suppose n pebbles fail. Then t is empty and A has only zeros and
ones. Write d for the number of pairs at z. Necessarily d≤3. Write
H for the number of B sites with at least two. No B site has four.
Heavy B sites have disjoint A neighborhoods consisting of empty
sites, so a≥2H.

* If d=0 the mass minus n is at most −1−a+2H−b<0.
* If d=1 no B site has three, since z can add one. Thus the mass
  minus n is at most 1−a+H−b. This requires H+b≤1. Each B singleton
  also has only empty neighbors since z can activate it. Hence a≥2,
  forcing H=1,b=0,a=2. Activate a singleton and combine its token
  with the heavy token at a shared empty neighbor.
* If d=2 or 3 no B site can have two. Every A site is empty since
  two arrivals at any B site create a token. For d=2 the occupied B
  sites have disjoint neighborhoods, else activate two of them.
  Thus a+b≥max(2,2(m−b))+b>3, but the mass requires a+b≤3.
  For d=3 even a B singleton could be raised to four, so a+b≥6,
  whereas the mass requires a+b≤5.

## Odd

Trim to minimal ceiling mass n+1, so every positive pile is odd.
If t is occupied reserve one pebble and apply ordinary to the rest.
If an A site has a pair, deliver one and apply ordinary to the
remaining stock, whose ceiling mass has fallen by one. Thus assume
t empty and A binary. Let P count pairs in B and d pairs at z.
Counting occupied sites gives P+d≥a+b+2.

If d≤m+b, send one from z to each of up to d occupied B sites,
then any remaining arrivals to one site. This creates at least
d−b additional tokens: after m−b activations at most 2b arrivals
remain, and pairing these loses at most b. There are at least a+2
tokens. Send all into A. Its total is at least |A|+2. If there
are fewer than two pairs, every site must be odd and the total
exactly |A|+2. Changing one token's chosen destination toggles
two parities, giving two pairs as needed.

If d>m+b, first spend m+b to create one additional token everywhere.
On B join sites sharing an A neighbor. This graph has no isolates.
Two disjoint edges would give two deliveries. Otherwise it is a star:
pairwise intersecting edges with no common vertex form a triangle,
which cannot cover m≥4 sites. Distinct leaves have disjoint A
neighborhoods, and every A site touches the center and a leaf.
Any occupied A site can receive a leaf token, leaving the center
and another leaf to give the second delivery. Any extra token at
a leaf allows that leaf to deliver twice to a common A site, leaving
the center and another leaf. An extra center token works by pairing
with two leaves. Failure thus requires a≥2(m−1), P=0 and
d≤m+b+1 (two spare arrivals make another token). This contradicts
P+d≥a+b+2.

Consequently for the two cliques with distinguished endpoints and
at least four active vertices on each side, active minimum degree
two suffices at all roots, using TwoWays at the other roots. This
strengthens CROSS_MATCHING.md and gives Graham with every odd partner
at order. It does not establish the universal partner property here.
cross_tokens.py checks finite budgets and the star classification
through six sites. The proof is informal.

## Sharp order threshold

Replace m≥4 by **|A|+|B|≥6**, retaining minimum degree two. This
is best possible because seven pebbles at z cannot reach t.
Here are the changes needed when m is two or three.

For ordinary d=1 there is still at least one singleton when H+b≤1.
For d=2 now a=|A|≥6−m. Thus a+b≥4 unless m=3 and b=0, when
the disjoint neighborhoods give a≥6. For d=3 use a+b≥6.

For odd d>m+b, the star argument works unchanged for m=3 when the
intersection graph is a star. In the triangle case any occupied A
site takes a token from a neighbor, leaving the other two donors
to supply a delivery. Any extra token similarly gives two arrivals
from one donor while the others pair. Failure therefore requires
a≥3, P=0, d≤4+b, contradicting P+d≥a+b+2.

For m=2 both donors touch every A site. After activation there are
at least T=2+P+floor((d−2−b)/2) tokens. If T=2 then P=0 and
d≤3+b, forcing a≤1, hence at least three occupied A sites.
If T=3 then P+d≤5+b, forcing a≤3 and at least one occupied site.
Two tokens with two occupied sites, three with one, or four without
any suffice. This completes the proof. cross_small.py checks the
small-case budgets for up to fifty A sites and P,d≤7.

In particular the two-clique family at active minimum degree two
has both base bounds exactly when its order is at least eight,
with no balance requirement on the two sides.

TokenBudget.lean passed standalone Lean 4.37.0-rc1 with warnings
fatal and standard axioms. It verifies the activation, star,
two-donor and ordinary two-pair arithmetic, not the routing.
