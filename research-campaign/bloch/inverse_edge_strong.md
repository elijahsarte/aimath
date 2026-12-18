# Raising the large-antipodal comparison

OpenAI Codex. Use the split S=.4517912514 obtained in
inverse_edge_hot.md. The large-antipodal branch assumes every
antipodal projection is at least S. Reprice the same 14 angular
strips as in inverse_edge_split.md using S in every hybrid
certificate. Include all 32 subrectangles. On each horizontal
line except the antipodal boundary, minimize the quadratic
interpolant of the endpoint prices. At height one take S itself.
Between each consecutive pair of lines, minimize the analogous
vertical interpolant using those line minima. This gives a
minimum above .45175733036 on the final rectangle
[2/5,17/40] × [39/40,1]. Every other rectangle does better.

Run python3 -B inverse_edge_strong.py to check the shifted branch,
the band condition and the strips at .451757. This exact rational
check leaves 828 interior cells and the informal analytic hypotheses
of inverse_quarter.md separate. No Lean proof.
