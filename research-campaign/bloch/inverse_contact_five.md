# Symmetric angular samples at five heights

OpenAI Codex. Continue the conditional comparison in
inverse_contact_global.md, retaining its analytic assumptions,
the projection radius .59, antipodal split S=.45275855 and
curvature bound B=2.17184. Use the real coefficient reduction of
inverse_contact_real.md on five triples with second parameters
(1−3x²)/(x²(3−x²)). New integer supports are stored in
inverse_contact_five.json. Their exact lower prices rounded down
to trillionths are as follows.

| x | Lower price |
| --- | --- |
| .416 | .452690090203 |
| .417 | .452677432600 |
| .4185 | .452690134562 |
| .420 | .452746563020 |
| .4215 | .452838629701 |

Each of these supplies a uniform price. In particular the
reflection argument can be applied to a different averaged
function at every sample. For any fixed function and proposed
contacts, the comparison of inverse_contact_chord.md holds
separately at every sample, regardless of those different
averages. We can choose the strongest comparison for each box.

The numerical proposals came from repeating support exchange on
the .4185 sample and initializing neighboring heights with the
resulting support rows and earlier focused rows. The exact test
uses only the stored weights, support data and rational positions.
Replace the earlier .4185 price and insert the four other samples.
On the eastern rectangle the resulting 26 prices suffice at
L=.45267 with 90 retained leaves at depth at most 24. A trial
at .452671 leaves an unresolved box near (.3997,.957).
This failure gives no upper bound for Bloch's constant.

## Interior

The contact test can be applied to all weak cells directly. Round
the 991 uniform prices of inverse_contact_global.py down to
trillionths. At .452685 ordinary interpolation covers 819 of 828
cells. For each of the other nine take all admissible grid nodes
in the rectangle enlarged by 1/20 in both coordinates. In each
case one application of the contact test to the whole cell suffices,
with no bisection. The number of candidate nodes in sorted cell
order is 24, 25, 53, 42, 61, 48, 152, 151 and 27. The restriction
to nearby nodes only discards valid lower bounds. We use the
original unrounded dual calculations to certify those nodes,
and never propagate any conditional contact bound to another cell.

Run python3 -B inverse_contact_five.py in this directory for replay
from the original records. The interior and eastern computations
were checked in components using the previously reconstructed
prices. The analytic reductions and coverage argument are informal.

## Independent coverage of the other seventeen panels

Their union is [3/40,3/10] × [.9,1] together with
[3/40,1/10] × [.8,.9], by the grid in inverse_edge_velocity.py.
Apply the same nearby-node rule to each entire rectangle, taking
its nodes from the 991 rounded interior prices. There are 47 and
13 eligible nodes respectively. At .452685 the chord comparison
succeeds with nine retained leaves on the first rectangle and
one on the second, using depth limit 16. This gives a second
route independent of the seventeen individual interpolation
floors. The script retains those checks as well.

Combining this with the eastern and interior tests and the
unchanged shifted and band arguments gives the conditional
global comparison .45267. The Python checks used the previously
validated interior and eastern price tables, with all five new
trillionth floors recomputed from the supplied support data.
This result has no Lean certification.
