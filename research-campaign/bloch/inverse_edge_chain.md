# Four more pairs in the reflected chain

OpenAI Codex. The previous 24 intervals left two geometrically
different critical neighborhoods, one near the top of the shifted
circle and one close to its horizontal diameter. Extend the sorted
508-point reflected grid selection at the following positions.

| Original row | Added grid positions |
| --- | --- |
| 62 | 124 and 130 |
| 131 | 262 and 500 |
| 248 | 266 and 496 |
| 244 | 272 and 490 |

Row 62 starts with weights 2/5 and 3/5 on the rows at 59 and 64.
Use row 128 for 131 and row 246 for both 248 and 244. Seven dual
exchange rounds at .452 supply numerical proposals. Repricing
uses the original exact row verifier and checks the packing. Just
inserting 62 and 131 left the intervals from 262 to 269 and its
reflection weak in the exploratory constant-cap calculation.
The last two insertions target that interval and its neighbor.

Use the original constant-cap comparison on each new interval,
also testing the monotonicity criterion of inverse_edge_monotone.py.
With upper ordinate b use auxiliary radius .834126 + .05 b rounded
to a millionth. If the six interval jets covering the ordinate range
all have strictly positive derivative, the endpoint value bounds
the whole interval. Take the smaller of the two certified caps.
With the new partition this suffices for the direct endpoint test
on all arcs, dispensing with any special integrated corrections.

The rational search found a passing threshold .4519689174 at
offset .0166944722. Run python3 -B inverse_edge_chain.py to test
this pair directly. The threshold is conditional on the prior
analytic reductions and concerns only the shifted branch.
