# Removing the gap-one cutoff

Informal theorem with exact finite checks. For k=t+1 the exterior
with parallel edges only at the apex is k-edge-colorable under the
degree and odd-set bounds, for all k. With some multiplicity above
two, degree and triangle bounds suffice.

Use puncture.md for multiplicities at most two. In the other case
take k≥10 first. Modify parity_exchange.md only as follows.

1. Use II for D>C or D=C≥2, I otherwise. Then 2h≤k in both
   cases and 2r+D≥k in II. Indeed 2r≥k−2+D−C in II.
2. Since r≥h−1, one core edge per color suffices when h+1>r.
   Here h≥(k−1)/2 and h≥5. The core has at least
   h(h−1)/2+1 edges by the earlier estimate. This is at least
   2h+1≥k, since h≥5. Balance as before.
3. In I it suffices to show K≤r+1. If C>D, then 2h≤k−1,
   r≥h and K≤D+2≤h+1 since a≥1. If C=D≤1 then K≤3.
   The required parity loss bound is 2r−C. Its difference from
   the actual loss is even, because the pre-loop room 2r−C is
   the sum of the residual color degrees minus r(r−1). A failure
   for even k therefore gives o≥k−K+2>k−r. For odd k it gives
   o≤K−2<r. The identical exchanges now work.

parity_small.py checks 562419 endpoint budgets including the smaller
sizes eight and nine (the latter excepted from its core size test).
The deduction above uses only k≥10.

For k≤9 with excess use small_apex.py. Permute the tips so the
port multiplicities are sorted. All tip pairs with multiplicity sum
at least k are forbidden by the triangle inequality for edges.
Among remaining pairs those with both multiplicities at most two
can always be inserted: even full tip degree costs just k−2.
Include a maximal subset of the other allowed pairs subject to
degree bounds. This can be done containing the input tip graph,
and maximality means every omitted allowed pair touches a saturated
vertex. The program checks all such subsets. By permuting colors,
apex edges can be preassigned consecutive distinct colors. The
search produces a coloring and checks its edges and incidences anew.

Counts for k=3 through 9 are 1, 4, 16, 54, 189, 643 and 2632.
Lower k cannot have excess. These are Python checks, not Lean.

Together with private_marks.md and the tight gluing argument,
this rules out any proper tight odd set leaving at most k−1 exterior
vertices in a vertex-minimal counterexample at fixed k. It leaves
larger exteriors and graphs without such a tight set.
