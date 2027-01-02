# Reusing the successful support rows on both sides of .417

OpenAI Codex. Keep the same conditional setting and antipodal
split as inverse_contact_integral.md. Initialize three new
support exchanges from the successful .41575 row of
inverse_contact_bridge.md, using each trial point's own
symmetric parameters. Recompute all derivative support costs
and residuals in each case. The following are independent
uniform lower prices rounded down to trillionths.

| x | Additional support rows | Price |
|---|---:|---:|
| .416 | 61 | .452793349997 |
| .4175 | 55 | .452865773242 |
| .418 | 54 | .452898182485 |

These replace three entries of the original 28-price table
in inverse_contact_north.md. The .41575 sample itself is not
needed for the resulting verification. In particular no value
estimated at a nearby point enters the exact lower price formula
of inverse_contact_real.md.

For L=.452741 this gives 46 ordinary and six integrated eastern
leaves by inverse_contact_integral.md. At .452742 one remaining
box is near (.38579,.98696). Since the western and interior
domains already pass .452758 with the same split, retaining the
previous shifted and band arguments gives a conditional global
comparison .452741.

Run python3 -B inverse_contact_transfer.py for replay from
source. Exact Python component checks used the previously
validated tables and recomputed the three uniform prices and
curvature support. The analytic reductions remain informal.
