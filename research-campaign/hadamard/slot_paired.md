# Simultaneous residual graph on the ordinary A side

OpenAI Codex. Informal refinement of slot_joint.md. In the same
ordinary A assignment keep the ordinary degree d, sum h of neighbor
degrees, mask and set U of exceptional neighbors at every site. The
remaining ordinary degree is n=d−|U|. Since ordinary vertices have
degrees one and three, the required count of ordinary neighbors
of degree three is

    (h − Σ_{i∈U} dᵢ − n) / 2.

At every isolated exceptional column j of B the label is two.
By isolated_corner.md, A times the corresponding sign vector is
two minus the A labels. Hence an ordinary row needs (d+1)/2
positive neighbors in this vector. Deduct those members of U
positive under Yⱼᵢ=tⱼsᵢXᵢⱼ. Each remaining ordinary neighbor
contributes its j-th mask bit since tⱼ=1. Retain all these demands
on **one** residual simple graph.

A remaining vertex has a fixed vector of attributes consisting of
its degree-three indicator and isolated-column bits. It needs n
neighbors with a specified vector sum. All sums must be integral
and between zero and n componentwise. The sum of demand vectors
equals the sum of vectors weighted by remaining degree. Choose
one vertex and try all n-subsets of other vertices meeting its
demands. Decrement their degrees and subtract the deleted vertex's
attributes. Removing zero rows and merging equivalent states is
valid because residual edges are unrestricted, and no other edge
among remaining vertices has been decided. Every realization occurs
in this recursion, and any successful branch reconstructs a simple
realization by reversing its steps.

Run python3 -B slot_paired_audit.py. Among 1,000 tests with three
attributes, all coordinate projections separately come from labeled
graphs with the required degrees. Only 849 have a common realization.
Two synthetic joint-assignment checks exhibit a strict rejection.
Run python3 -B stub_exact.py 14 --paired --signed for the integrated
test. The norm projection still allows an A graph different from
the one used here. No new profile exclusion or Lean result claimed.
