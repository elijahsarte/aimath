# A product range without oddness in the other factor

Let L be a two-clique graph as in CROSS_TOKENS.md with n≥8 and
active minimum cross degree two. Its pebbling number is n. Let
G be any connected graph of order m and pebbling number p. Then
the following sufficient condition implies Graham for L and G:

    (n−8)(p−m) ≥ 7(m−1).

In particular every fixed graph with p>m is covered for all
sufficiently large such L. For m≥2 one uniform sufficient size
when p>m is n≥7m+1. This conclusion uses no odd condition on G.

At a distinguished target the ordinary proof in CROSS_TOKENS.md
uses only moves to the preceding layer. A single delivered pebble
therefore has a binary ancestry tree of depth at most three,
using at most eight original pebbles. At a covered target there
are two common neighbors for each other nonneighbor. To see the
corresponding cheap bound directly, suppose there is no solution
by moves decreasing distance. The neighbors have at most one
pebble each. Every distance-two site has at most three. Those
holding pairs have disjoint gateway sets consisting of empty
neighbors, at least two per site. The total is at most n−1.
Here ancestry costs at most four.

By setting aside the leaves of one successful tree and repeating,
any n+8k pebbles can deliver k+1. The chosen leaves alone replay
their tree, so there is no need to charge other moves in the
original sequence. Apply linear_partner_graham with c=8,q=n.
Its strict ratio inequality is equivalent over integers to the
displayed condition. More locally the bound at a covered target
is (n−4)(p−m) ≥ 3(m−1). At a distinguished target the proof of
linear_partner_demand also credits seven times the initial mass
already on the target L-coordinate. These are informal applications
of the earlier formal transfer theorem. They leave the class-zero
versus class-zero case with no surplus unresolved.
