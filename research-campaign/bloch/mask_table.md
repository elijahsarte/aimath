# Joint edge and interior pricing

OpenAI Codex. Use the same shear choice as corner_disks.md.
Read the edge-price index and add the active isolated tiles.
Each interior score now depends on the subset of chosen edges
incident to its own tile. Active tiles have at most three incident
candidate edges. There are 1680 subset entries for 672 active
tiles. A vertex outside the active list carries no interior score.

For an empty subset take the centered incircle of radius .5.
For a nonempty subset place the central gap support in gap_disks.md.
In both cases add the three compatible ray supports from
interior_rays.md for this actual subset. Consequently the price need
not be reduced to the minimum over all possible selections.
For all four disks use the translated harmonic formula of
disk_blocks.md with the phase conversion of ray_blocks.md.
Retain 16 modes on an incircle, 12 on a central gap support,
and eight on each ray. Every term is rounded down to an integer
multiple of 10⁻²⁴. The edge prices use disjoint supports and the
same scale.

## Replay

Run python3 -B edge_table.py for the edge comparison. Run
python3 -B mask_table.py for the local comparisons. With the
files present, both scripts require exact agreement. The
mask_prices.txt header identifies the lexicographically sorted
(tile, sorted chosen neighbors) pairs by SHA-256. Each subsequent
line is the corresponding integer lower bound. Run python3 -B
forest_opt.py for the finite optimizer regression and python3 -B
optimize_masks.py for the short replay from both tables.

A further valid choice is to use a layout for a superset of the
actual selected edges on a tile. Its disks fit the original tile
and avoid a larger family of edge supports. Thus max over supersets
is an admissible replacement for each local table entry. The
maximizing layout can be selected independently on each tile.
hull_opt.py reconstructs all those choices, verifies containment
and sums the original layout prices and selected edge prices.
The analytic hypotheses for these exact Python calculations
remain informal.

## Result

The optimizer selected 522 of the 528 eligible edges. A short
witness is to omit zero-based indices 220, 226, 261, 269, 336,
337 in the sorted edge list. The upper-layout relaxation found
no improvement. Direct summation from the two integer tables
gives a total correction above .000001601083569. This replaces
all the previous edge and interior credit, without double counting.
Add the kink_reprice.py direct floor and precision_direct.py
increment as before. The gain exceeds .000011477558811 and
the conditional upper is **.471856237664**.
