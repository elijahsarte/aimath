# Simultaneous individual attachments and walk assignments

OpenAI Codex. Informal refinement of slot_cross.md.
For every ordinary A row keep the triple (degree class, attachment
code, h). Choose one expansion of its code into individual
exceptional neighbors and a mask of the correct weight. A given
exceptional neighbor consumes one unit of the corresponding leaf
or higher-degree budget. For each such neighbor subtract the mask
bits from its five required counts of incident ordinary rows with
the indicated positive signs. For each set bit subtract the code
and h value from the corresponding column totals. Optionally
require the chosen mask and neighbor expansion to extend to a
central row as in ordinary_row.md.

At termination every count must vanish. Equal triples can receive
masks in nondecreasing order by permuting the triples together
with their assigned neighbors. The recursion therefore tests
existence of a single witness for the ordinary assignment, individual
attachments and exceptional walks. It still relaxes consistency
with the unchosen ordinary A edges and among central rows.

Run python3 -B slot_joint_audit.py for 1,000 comparisons against
direct expansion and permutations, including mixed requirements
from different assignments, plus 100 guaranteed feasible cases.
Run python3 -B slot_cross_audit.py for eight additional integrated
checks and python3 -B stub_exact.py 14 --joint for the profile.
