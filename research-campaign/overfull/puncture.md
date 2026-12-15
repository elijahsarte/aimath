# A missing exterior edge at full apex degree

Informal theorem with 22 finite certificates. Suppose k=t+1, t≥2,
every port multiplicity is at most two and the degree and odd-set
bounds hold. The exterior need not be complete. Then the quotient
has a proper k-edge-coloring.

If the complete exterior is admissible, use borderline.md. For t=2
a missing exterior edge leaves a star. For t=3 the only obstruction
to completion is two double tips. They must be nonadjacent by the
triangle bound. Their edges to the remaining vertex may each use
one color of the opposite double tip. For t≥4 the constructions in
borderline.md require only that c≤k and, for even t, c≤t.
Thus suppose t=2m≥4 and c=k. There must be a missing exterior edge
uv by whole-set capacity. Complete all other exterior edges.

Take as core tips the s double tips and u,v, without repetition.
Write h for their count, r=t−h and a for their total ports.
The number of singleton ports outside is b=k−a. The core including
the apex has h(h−1)/2−1+a edges. First suppose

    r≥3,     h(h−1)/2−1+a ≥ k(h+1−m).

Color the core by the complete exterior result, then drop uv.
Indeed k−h=r+1≥4. Balance the color sizes by interchanging along
alternating paths between colors differing by at least two. One
such path favors the larger, and swapping strictly reduces the sum
of squares. Thus each color has at least h+1−m core edges.

At x reserve the b unused colors for outside stubs. At each core
tip use all free colors as stubs except at u and v. At endpoint w
omit δ_w=3−m(w) free colors, using disjoint omission sets. This is
possible since each sees r+δ_w free colors and the other omits at
most three. All tips now have r stubs. For each color i let e_i
count its core edges including apex edges, and let δ_i indicate
omission. The number of stubs of color i is

    L_i = h+1−2e_i−δ_i ≤ 2m−h = r.

Since t is even, r−L_i is odd exactly when δ_i=0. The number of
odd residuals is k−(2h−a+2)=2r−b. This is exactly the excess of
Σ(r−L_i) over r(r−1). Allocate loops and split as in detachment.md.

For m≥6 the two displayed assumptions always hold. Indeed h≤m+2,
r≥m−2, a≥2h−4. Replacing a by 2h−4, the difference between left
and right of the second inequality decreases with h up to m+2.
At m+2 it equals (m−6)(m+1)/2. For 2≤m≤5, puncture.py enumerates
the remaining 22 types indexed by t, s and the unordered pair of
endpoint multiplicities. Each witness is checked edge by edge.
Digits 0 through A list the exterior colors in lexicographic edge
order skipping uv. Ports take consecutive colors first, starting
with the double tips. No Lean verification of this construction.
