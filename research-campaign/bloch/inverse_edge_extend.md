# Direct Hermite continuation over the final twentieth

OpenAI Codex. Under the hypotheses of inverse_edge_slope.md, let
L=.451503 and suppose the antipodal projection is everywhere at
least L. On the rectangle 3/8≤t≤17/40, 19/20≤v≤1, the three-ray
expression H is at least L for every orientation. This is a
conditional regional estimate with an informal analytic argument.

Use D=1/20 and the same three tangent witnesses as before. The
new slope price changes by −μ(L−T) at each endpoint relative to
T=.4515. Since each μ is at most 40, the coefficient of A−L
in the Hermite argument stays nonnegative. The three interior
prices at v=19/20 change by +(L−T) times their respective sums
of antipodal weights. Their interpolation uses the horizontal
cap there and gives a lower bound for all orientations.

For the vertical third derivative retain the full combinations
of phase and weight derivatives before taking absolute values.
For a summand w p(θ), write k=w′, l=w″, m=w‴ and u=θ′, z=θ″,
j=θ‴. Its third derivative is

    m p + (3l u+3k z+w j)p′ + (3k u²+3w u z)p″ + w u³p‴.

The centering of p is permitted since the weights sum to one.
The first two phases have velocity −β. The third has velocity
2t/(1+t²v²)−β and further derivatives obtained by differentiating
this expression twice. The first two weights have derivatives
±(1−t⁴)/(4(1±t²v)²), and the third is the complement. Apply the
weighted Parseval bounds for the absolute second and third
derivatives, with β in the hull of the two endpoint parameters.

In python3 -B inverse_edge_extend.py, both tangent floors are
positive. After paying M D³/6 the two line margins exceed .000108.
At .451504 the last interpolated slope test fails for these data.
This uses no line at v=39/40. The joint comparison requires checks
on all other regions.
