# One direct corner after the stronger split

OpenAI Codex. Keep the analytic reductions of inverse_quarter.md
and the interpolation rules used in inverse_edge_joint.md.
Use split S=.4517912514 and goal L=.451757. The shifted and outer
angular parts are checked separately in inverse_edge_strong.py.

Reconstruct all 991 node prices as in inverse_edge_joint.py.
At the higher S reprice all hybrid rows, retaining maxima with
the valid earlier bounds. Recheck all 828 interior cells at L.
The successive lists after neighbor interpolation have lengths
100, 2, 1 and 1. The last rectangle is

    [21/40,43/80] × [9/40,1/4].

Its upper right node only reaches .451725445709 under this procedure.
Regenerate a hybrid corner witness with six exchange rounds at S.
The rational replay of the new price exceeds .45866841189.
Taking the maximum of this and the old price, then applying the
same interpolation rule, now gives a floor above .45355232 on
this rectangle. The separate checks used recovered exact rational
prices for the lower-level reconstruction, with no float in the
final comparison.

Run python3 -B inverse_edge_corner.py to rebuild the whole chain
from the underlying certificates. The only new certificate is
inverse_edge_corner.json. The analytic argument is informal.
