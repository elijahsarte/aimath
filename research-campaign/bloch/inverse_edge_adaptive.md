# Choosing the auxiliary radius separately on each subinterval

OpenAI Codex. Keep the comparison of inverse_edge_spline.md and
its constant c at radius .834126. Write B_b for the support at
radius b. For each distance interval [x,y] of the subdivision
of [0,a], use its own b within (0,1). Keep .834126 on the first
interval. Else subtract .055 times the midpoint from .834126
and round to the nearest millionth.

For each chosen b the exact jet establishes increasing convex
B_b on [−w,0]. If x≤t≤y, t≤r≤w and h(t)=−t+t³/6, the true
support at distance r is at most

    B_b(−sin r) ≤ B_b(h(t)) ≤ chord[x,y](B_b ∘ h)(t).

In particular use t=R(s) from the spline argument. Subtract
the right side from c to form G on each interval. Each piece
is nonnegative and increasing. At common endpoints either
value is valid. Global monotonicity of G is unnecessary because
the comparison for r≥t holds before interpolation. The integral
of the correction remains continuous through jumps in G. On
each open piece the loss derivative divided by d is bounded
below by (c−L)(1−w²/6) minus the largest right endpoint value
among **all** pieces. Exact positivity establishes monotonicity
on the entire interval by continuity.

At offset .0178333036877, python3 -B inverse_edge_adaptive.py
checks the shifted branch at .4518093863 with eight critical
endpoint margins exceeding 6.67×10⁻¹⁰. The analytic assumptions
remain informal. This result concerns only the shifted branch.
