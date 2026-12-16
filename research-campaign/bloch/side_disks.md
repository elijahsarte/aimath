# Translated edge disks and optimized trials

OpenAI Codex. Conditional on the same informal bridge and deformation
assumptions as metric_price.md.

## Geometry

In the equilateral triangles of side √3 retain the original midpoint
disk of radius .433. On the same edge place two additional centers
at signed distances ±δ from its midpoint with δ=.54, each carrying
radius r=.107. The midpoint and side disks are tangent. In one
triangle, a side center is at least a=√3/2−δ from either vertex on
its edge, so it lies at least a√3/2 from each other edge. This
exceeds r. For side centers on distinct edges with distances s,t
from the common vertex, the squared distance is
(s−t)²+st ≥ a² > (2r)². A midpoint on a distinct edge lies at
distance at least (√3/2)²=.75 from the other's edge line, exceeding
.433+r. Thus all new half disks fit and have disjoint interiors.
The closure selection from edge_credit.md now accepts or rejects
the three disks on an edge together. Incircles on unused tiles are
still permitted. Summing over both signs also avoids choosing an
orientation for the reflected copies.

## Forcing and tail control

Translate ζ to η=ζ−iσδ where σ=±1. Both local charts have the same
tangential offset, because −conj(ζ)=−conj(η)+iσδ. This retains the
parity (−1)^(m+e) for the smooth tests of edge_credit.md. Use those
tests for m≤4, radius r, with the moments of
(1/2+iσδ+η)^k η^a conj(η)^b. Multiplication by the linear factor
gives the two-term recurrence in side_disks.py. The constant in
that recurrence stays the same for the conjugate gradient, where
only the mode changes by conjugation.

On the left half |1/2+iσδ+η|² ≤ 1/4+(δ+r)² ≤ .818².
Apply the spectral_modes.md Cauchy estimate on each active half,
now with chart bound .818 and contour radii from .83 to .99.
If no such contour is certified for either required half, take
zero credit on both side disks. Otherwise for the larger Taylor
tail τ use pairing error at most

    τ (cap−1) (m+2) r^(m+3)/2

on the whole disk as in edge_credit.md. The determinant-one spectral
bound cap covers both halves. Orthogonality prices the nine real
modes per disk. No claim of exact optimization is required.

## Search and certification

On the midpoint disk take F as a lower bound for forcing, E as
an upper bound for metric energy. For positive F,E the scaled trial
(F/E)v certifies F²/E ≥ 2F−E. Round the former down to a multiple
of 10⁻²² before taking the better bound. For other signs retain
the original certificate.

The numerical proposer explore_kink.py uses linear shear dependence
of all 153 smooth and 16 projected kink pairings at the zero
deformation. It prices all midpoint edges in the Euclidean metric
and does coordinatewise quadratic interpolation on the resulting
approximation. The incidental choice of the final integer millionths
is fixed in optimized_metric.py. Its exact calculation uses the
full signed direct price, the rescaled metric midpoint tests, the
translated disks and the same closure rule, independently of the
numerical model.

Run python3 -B optimized_metric.py in this folder. The exact
correction exceeds .000001186465583. The resulting conditional
upper bound is **.471856433441**. No Lean certification.
