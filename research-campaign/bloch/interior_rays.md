# Three interior disks on the vertex rays of every active tile

OpenAI Codex. Keep the reflected hypotheses of gap_disks.md.
This additive correction works independently of which eligible
edges are selected. In particular it also works when the terminal
supports of corner_disks.md are used.

Write J for the set of selected outward normal indices, and
place a disk centered at −d n^k for each k in {0,1,2}. In addition
to the previously priced supports take the following parameters.

| Condition | d | Radius |
| --- | --- | --- |
| J empty | .579 | .0789 |
| J consists exactly of k | .763 | .1179 |
| Otherwise | .556 | .097 |

For an empty set of edges the first choice clears the centered
incircle. With one edge the ray away from that edge has room for
a second inscribed disk beyond the larger gap disk of radius .355.
The last choice fits between a pair of midpoint supports and
their translated neighbors. These distances can all be verified
without relying on an optimal packing. For each of eight masks
the script lists the existing supports and checks each new disk
against them and against previously added disks by squared
distance in complex ball arithmetic. Its distance from every
edge line is at least 1/2−d/2, strictly larger than its radius.

Use the same twelve interior modes, shift formula, and local
tensor bound as in gap_disks.md. Even at d=.763 the weight
ratio at i=101 for k=11 is below one. The additional support
lies inside |W|<1 in all cases. For a fixed tile there are only
five possible triples of prices, one for no selection, three for
single selections and one for every larger selection. Add the
minimum combined price over these possibilities. When the two
unchanged terms of a triple already pay the current minimum,
the third term can be skipped by nonnegativity. Summing the
minimum prices separately over all active tiles accounts for any
edge-selection outcome at the same fixed shear weights.

Run python3 -B interior_rays.py. The 2016 extra disks give a
selection-independent additional credit above .000000003060075
by exact Python. This lower bound uses the original spectral
division and can be increased by the factor in angular_tensor.md.
It applies to both gap_disks.py and corner_disks.py because the
distance checks include all five edge disks.
