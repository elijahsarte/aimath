# Weighted comparisons between opposite arcs

OpenAI Codex. In inverse_edge_boxes.md the two projections enter
the joint bound with equal weight. For positive integers m,n,
multiply the dual data for the first endpoint by m and those
for the second by n. The same argument applies with residual
m r + n conjugate(s). Scale both rounding budgets and round the
joint norm upwards after combining, before taking the common
penalty. Denote the resulting lower price on the weighted sum
by J(m,n). If the first endpoint is bounded above by u, the
second has lower price

    J(m,n)/n − (m/n) u.

Take the maximum over the chosen ratios and both first endpoints.
The ratios may be chosen independently for each projected bound,
since all the supporting lines hold simultaneously. Swapping the
two endpoints and exchanging m,n conjugates the combined residual,
preserving the penalty exactly.

At threshold .45209 and offset .0160886301 there are four weak
arcs and ten unordered pairs. The unweighted depth-12 comparison
left (124,269), (127,490), (269,269) and (490,490) open. Using
ratios 1, 2 and 1/2 leaves only (269,269) and (490,490) open.
Adding ratios 4 and 1/4 did not resolve either one. The next
step is to strengthen individual endpoint prices on 269 and 272,
whose reflected arc starts at 490. These are failed sufficient
tests, without a claimed .45209 bound. Run python3 -B
inverse_edge_weighted.py for the three-ratio comparison.
