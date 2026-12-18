# A ternary graph equation on both axes

OpenAI Codex. Informal reduction using slot_arc_parity.md. Given
candidate rows of the ordinary central rectangle, use attributes
U and neighbor sums V as there. For each individual ordinary site
use an independent block with one coordinate per attribute. A
candidate contributes its V vector at this block. Retain a further
coordinate per ordinary row-column intersection as before, with the
row supplying the bit and the column supplying its negative. On
each axis introduce one vector per possible undirected edge ij.
This contributes Uⱼ to block i and Uᵢ to block j. An edge excluded
by every remaining reciprocal upper mask at either endpoint need
not be introduced.

Work over the field of three elements. In any completion the sum of
all chosen site vectors is a sum of edge vectors. Use the actual
adjacency bits as coefficients. Conversely relax each edge bit to
any field element, and at every site except the tested one replace
the choice by the affine hull of its vectors. With a fixed vector
at the tested site, the sum of it and one reference vector at every
other site must belong to the span of the edges and all differences
from the other reference vectors. Failure certifies impossibility
of that choice. Reapply binary propagation and this test until
stable. The code adds groups to the basis by binary recursion,
so each leaf includes exactly the other groups. Positive and
negative field coefficients use two disjoint bit sets.

For strictness take degree-one ordinary rows in two classes of
sizes two and four. Each must have its partner in the opposite
class. Use one-hot tails of length four and zero ordinary column
degrees, with adjacency threshold zero. The binary test does not
reject, but the directed counts of the same cut would have to be
two and four, unequal even modulo three. This abstract obstruction
survives all preceding reciprocal and parity deletions.

Run python3 -B slot_ternary_audit.py for exact comparison to
enumeration of affine scalar sums on 500 small systems, 300 valid
signed bit and graph controls, and the strict example. The combined
search is python3 -B stub_exact.py 14 --ternary --signed. No real
profile count or Lean claim.
