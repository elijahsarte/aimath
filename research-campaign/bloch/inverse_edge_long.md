# Reaching .452 on the shifted circle

OpenAI Codex. Keep the shifted geometry and analytic reductions of
inverse_edge_chain.md. Add the following six reflected positions to
its 32-node chain. In each seed take the indicated convex mixture
of dual weights and multipliers, using the first weight displayed
and its complement. Reindex the extra disk constraints independently
in each half of the mixture.

| New row | Positions | Seed rows | First weight |
| --- | --- | --- | --- |
| 57 | 117 and 137 | 54 and 59 | 2/5 |
| 61 | 123 and 131 | 59 and 62 | 1/3 |
| 247 | 267 and 495 | 248 and 246 | 1/2 |

The numerical exchange uses seven rounds targeting .4521. Keep
only active supplementary constraints. The exact verifier reloads
the rational data, checks the packed indexing and prices all nodes.
Recompute each arc's support upper bound with the same six-piece
test as before. The unequal-endpoint test passes on all 38 arcs at
.4520197492 with vertical offset .0161766039.

Run python3 -B inverse_edge_long.py for the exact arithmetic. This
comparison concerns the shifted case only. The complementary angular
rectangles require their own checks at the stronger split.
