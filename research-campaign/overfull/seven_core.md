# Five colors on seven vertices

OpenAI Codex. Exact finite result with an informal extension
argument. A simple graph on seven vertices of maximum degree
at most five has an edge coloring with five colors exactly
when it has at most fifteen edges.

Necessity follows since a matching has at most three edges.
For sufficiency add edges until fifteen are present or until
no further edge respects the degree cap. In a maximal graph
the k vertices of degree below five form a clique. For k=0
the degree sum is odd. For k≥1 each of the 7−k remaining
vertices has at least k−1 neighbors in this clique. Thus
the total degree is at least

    5(7−k) + k(k−1) + (7−k)(k−1) = 28+2k ≥ 30.

So the procedure always reaches fifteen. The exact Python
certificate seven_core.py checks all 23604 labelled graphs
at fifteen by listing six missing edges covering every vertex.
It constructs and verifies five disjoint three-edge matchings
covering each graph. The first remaining edge fixes the next
color up to permutation. Only seven graphs cannot be extended
to sixteen edges, each a K₆ with an isolated vertex.

Consequently every sixteen-edge graph under this cap is
edge-critical with chromatic index six. The program separately
checks all 70560 single-edge deletions from 4410 labelled cores.
Every larger overfull seven-set under this cap contains such
a core by arbitrary edge deletion. In particular the strict
shores of shore_direct.md contain a minimal obstruction with
a coloring after each deletion, independently of the structure
across the cut. This does not supply a coloring outside the
shore. No Lean verification of the enumeration.
