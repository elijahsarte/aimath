# Distance interpolation of the lower shifted supports

OpenAI Codex. On critical arcs 14 and 23 use the support B of
inverse_edge_quadratic.md, with auxiliary radius .834126.
For 0≤r≤w<.17 let h(r)=−r+r³/6. The interval jet gives B′>0,
B″>0 on [−w,0], so B(−sin r)≤B(h(r)). This last function is
decreasing and convex, since h is decreasing and convex.

Use the same a<A<w as inverse_edge_integral.md. Interpolate
B(h(r)) by chords at 16 equal intervals on [0,a]. The difference
G between c=B(0) and this piecewise linear majorant is increasing,
nonnegative, and below c−B(−sin r). If the angular distance from
the minimum to the endpoint under consideration is d≤a, subtract

    ∫₀ᵈ (s−s³/6) G(R(s)) ds

from the sixth order upper comparison for (c−L)(1−cos d).
Here R(s)=s on the higher endpoint and R(s)=a−s on the lower,
since A−s≥a−s. Each integral is rational on affine pieces of G.
The derivative of the resulting comparison divided by d>0 is
at least (c−L)(1−w²/6)−G(a)>0. Thus the same endpoint argument
works with this improved loss. The remaining two critical arcs
use the secants of inverse_edge_chord.md.

At offset .0178289662764 the shifted branch passes .4518085728.
The smallest of the eight endpoint margins exceeds 5.61×10⁻¹¹.
Run python3 -B inverse_edge_spline.py. This is an informal analytic
comparison with exact Python checks for the shifted branch only.
