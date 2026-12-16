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

### Structure forced by the numerical exception

In the exceptional case (k,j,s)=(17,2,16), let W be the shore of
size 16 and R=S\\W. The proof above gives

    32 = s(k+1−s) ≤ D(W)+C ≤ D(S)+C ≤ 21+11 = 32,

where C is the center cut size. Every inequality is therefore an
equality. Since D(W)+C=17|W|−2e(W), equality forces W=K_16.
Also C=11 and D(R)=0, so every vertex of R has degree 17 in G[S].
Consequently

    Σ_{v∈R}(17−deg_R(v)) = C = 11.

Writing r=|R|, simplicity gives r(18−r)≤11. Handshaking gives
17r−11 even, hence r odd. For 1≤r≤17 the left side is at least
17, so r≥19. Under the ambient n<51 and exterior order at least
three, r≤31. The local degree constraints alone are realizable at
r=19: the residual degree sequence (17 repeated 18 times, 6 once)
is graphical by Erdős–Gallai.

However, R itself is overfull. Its induced edge count is
e(R)=(17r−11)/2, while its odd-set threshold is
17(r−1)/2. The difference is exactly three. Thus under the
no-overfull-set hypothesis of the converse proof, the numerical
exception is impossible. This removes the exception to the claim
that both shores of a clustered center have size at least k. The
replay in exception17.py checks the arithmetic for all odd sizes
19 through 31 and the Erdős–Gallai test showing why the local
degree constraints by themselves did not suffice.
CenterShore.lean now formally proves the residual odd-set inequality
for odd r≥19 and combines it with the scalar center-shore bound to
eliminate the exception under the residual no-overfull capacity,
with warnings fatal and only the standard Lean axioms. The graph
equality-to-structure deduction remains informal.
