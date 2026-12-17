# Early comparisons for the major graph action

OpenAI Codex. Run python3 -B prefix_orbits.py 3333 from here.
This changes the representative convention to compare edges in
increasing row order with zero preferred. The group acts by a
permutation of edge positions. Comparing bit k with the bit in its
image performs the inverse action, which ranges over the same group.

After d rows, the known edge indices form an initial interval. For
each group element retain the first position at which either side
is unknown, unless a first difference was encountered earlier. A
strict win stays a win on every completion. A loss discards that
whole subtree. The recursion separately counts its labeled leaves
by exact residual degree recursion with memoization by histogram.
This works because only pairs of still unprocessed vertices remain
undecided. The base-16 histogram has no carry with eleven vertices.

Every surviving leaf is checked again by the full forward action,
including equality of the stabilizer count to the surviving list
length. The orbit sum, raw recursion and Python degree count must
agree in each block. The independent Burnside total and all the
coloring and overfull witness checks of fourteen_orbits.py remain.
The original engine is still the default there.

The small profile 3334444 reproduced 37 orbits, 553 configurations
and 1,393,560 labeled cases. Profile 3333 returned 24 blocks,
16,348,892 orbits, 4,116,470,688 configurations, 1,372,531,529,073,600
labeled cases, 377 Python fallbacks and 48 weighted strict overfull
outcomes. These are exact finite checks under the prior reductions.
