# Recovering incircle energy after edge selection

OpenAI Codex. Under the analytic hypotheses of reflected_bridge.md
and the chart and strip certificates of edge_credit.md, the selection
can leave usable area inside an active tile. Keep the incircles
already used for tiles without selected edges. On each other active
tile define one disk in its own inverse coordinates. Let the three
outward unit normals be 1,n,n².

| Selected edges | Center from tile centroid | Radius |
| --- | --- | --- |
| 1 | −.29 times its normal | .355 |
| 2 | .2625 times the remaining normal | .2375 |
| 3 | 0 | .067 |

For displacement t along a normal, its projection b on another
normal is −t/2. The distance to that edge line is 1/2−b and the
squared distance to its midpoint is 1/4−b+t². For each direction
check the line distance is at least the proposed radius. For every
selected edge check also that the line distance exceeds or equals
the radius plus .144, and that the midpoint distance is at least
the radius plus .433. This gives disjoint interiors with all the
edge disks. Distinct tile interiors lift disjointly on the source.
The same flat tile orientation applies throughout a reflected
chart, so the local outward normal with index i maps in the
unrotated flat coordinate system to

    (−1)^o n^(s+j+(−1)^o i).

Here s,o and rotation j come from the incident strip record as
in disk_credit.md. Match that direction to the exact difference
of adjacent centroid keys, whose first two coordinates encode
twice the coefficients on 1 and i√3. The remaining key coordinates
distinguish the sheets. This association requires the word equality
certificates of edge_credit.md.

For center c and radius r use the interior test of disk_credit.md,
taking twelve modes at c. The new constant term price before the
spectral division is Re(D h₀)² r⁴/16 by scaling. The other prices
are the same as in disk_credit.md with ρ replaced by r. The linear
orientation and hence the constant term phase remain unchanged
after translation.

To justify the shift, write L=Σ ℓ_j W^j and denote by M the bound
for Σ_{j≥1}|ℓ_j| of positive_chart.md. The coefficient of order k
in L″ about c is

    Σ_{i≥k} (i+1)(i+2) ℓ_{i+2} binom(i,k) c^(i−k).

After entries through i=100 the error is at most M times the first
omitted scalar weight with c replaced by |c|. Indeed the ratio of
successive weights is |c|(i+3)/(i+1−k), bounded by one for i≥101,
k≤11. For c=0 the omitted terms vanish. The translated disks lie
inside |W|<1, ensuring analyticity and the exact angular cancellation
of all higher modes against the finite trial.

## Verification

Run python3 -B gap_checks.py and python3 -B gap_disks.py. The first
checks 714 directional incidence records, all seven nonempty edge
patterns, three centered Taylor and pricing comparisons, and sixteen
rescaled smooth/interface identities. With the side_metric.py
trials the second found 294 active tiles with one selected edge,
105 with two and 54 with three. The additional credit exceeds
.000000004408862. This raises the correction above .000001594526944
and yields a conditional upper of **.471856240897**. These checks
are exact Python within the informal reflected chart assumptions.
