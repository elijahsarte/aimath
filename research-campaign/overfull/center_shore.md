# The two shores of a clustered cut

OpenAI Codex. Work under the hypotheses of close_cuts.md.
Every relevant cut has both shores of size at least k−2. If a
center has at least three relevant toggles, both shores have size
at least k. A shore of size k−1 survives the arithmetic only for
k=17 and j=2.

For a relevant shore of size s, the local deficiency bound and
simplicity give s(k−1−s)≤k+2j−1. On the interval from 2 to k−3
the concave left side is at least 2(k−3). This exceeds the right
side for k≥6j+5 and j≥2. Thus s≥k−2.

A center with at least three relevant toggles is itself relevant
and has cut size at most 2j+7 by toggle_center.md. The global
deficiency bound gives s(k+1−s)≤k+4j+7 for either of its shores.
If s=k−2 this would imply 3(k−2)≤k+4j+7, impossible. If s=k−1
it implies k≤4j+9, which together with k≥6j+5 and j≥2 forces
k=17 and j=2. Graph existence in that case remains open.

If one center shore has size exactly k, its deficiency sum is
at least k−C by simplicity, where C is the center cut size.
The opposite shore therefore has deficiency sum at most
2j+C≤4j+7. This upper bound controls both unused holes and all
crossings to the exterior from the opposite shore. At least
k+h−4j−7 ports of the heavy endpoints lie in the k-vertex shore.

center_shore.py checks 19,764 parameter pairs through k=500 with
exact integers. The graph proof is informal and independent of
the finite checks.
