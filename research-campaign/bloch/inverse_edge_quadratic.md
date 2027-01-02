# Integrating the convexity remainder

OpenAI Codex. Keep the 24-arc chain of inverse_edge_chord.md.
On arcs 14 and 23 the bound B(y) has B″≥2q for q=.586.
The derivative check uses 16 equal pieces of [−D,0] for D=.17
at auxiliary radius .834126, and exact rational interval jets.
Thus B(y)−q y² is convex there. Using its secant and the slope
bound 1.144 of the earlier chord gives, with δ=−y,

    B(y) ≤ B(0) − [(1.144+qD)δ−qδ²].

The bracket increases throughout [0,D]. Put b=1−w²/6 with w
the upper bound for arc length. At distance r from the zero
ordinate endpoint, δ=sin r≥b r. In the notation of
inverse_edge_integral.md one also has r≥R(s). Hence the lower
bound for the subtracted integral is

    (1.144+qD)b² ∫₀ᵈ s R(s) ds − q b³ ∫₀ᵈ s R(s)² ds.

Indeed the bracket is nonnegative and the kernel satisfies
sin s≥b s. The second integral is d⁴/4 at the higher endpoint,
and a²d²/2−2ad³/3+d⁴/4 at the lower. The derivative test for the
new majorant follows already from the larger linear coefficient
because the quadratic correction adds a nondecreasing function.

At offset .0178258828773 the shifted arcs now pass .4518079942.
The eight critical endpoint margins all exceed 2.22×10⁻¹⁰.
Run python3 -B inverse_edge_quadratic.py for the exact finite
calculation. The analytic argument remains informal, and this
does not address the large-antipodal case.
