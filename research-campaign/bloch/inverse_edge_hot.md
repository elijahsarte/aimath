# Renewed endpoints of the four limiting arcs

OpenAI Codex. Under the assumptions and notation of
inverse_edge_integral.md, the shifted test alone reaches
.4517912514 with vertical offset .0177366690894.

The active arcs are 6, 7, 14 and 23 in the zero-based chain.
Their two pairs of reflected endpoints are controlled by
sample indices 59, 64, 128 and 246. Starting with the renewal
supports use seven exchange rounds at nominal target .452.
The stored integer rows are the best encountered in those
rounds, packed to retain only active supplemental disks.
The floating exchange proposes witnesses only.

Retain the nonconstant support cap and the same rational
distance bound F from inverse_edge_integral.md. On arcs 6 and
7 take D=.0402871424 from the lower ordinate and D=.04096893315
from the higher one. On arcs 14 and 23 use .02925650581 and
.13983101416 respectively. Every margin over F(D) exceeds
5×10⁻¹¹. The distances sum to more than the angular width
bound in each case. All remaining arcs pass the earlier test.

Run python3 -B inverse_edge_hot.py for exact rational verification.
This improves only the small-antipodal comparison. Its analytical
interpretation remains informal.
