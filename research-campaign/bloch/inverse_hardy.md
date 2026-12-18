# Weighted Hardy bound for shifted curvature

OpenAI Codex. Work under the normalized derivative hypotheses of
section_double_zero.md. This analytic argument is informal. Write
z=iD+Su with |u|=1, choose |z|<b<1, put ν=z/|z|, a=1−b²,
r=|z|/b, y=r², and let F(w)=a f′(bνw). Thus |F|≤1 in the disk
and F₀=a, F₁=0, |F₂|≤ab². For L=S/a and M=−LSu/z the shifted
curvature y″+y (using y here only in the original projection
notation) is

    Re (L F(r) + M r F′(r)).

Take arbitrary complex c,d with q=1+c+d nonzero. Let
P(w)=1+c w/r + d w²/r² and g=PF. Put H=M/q and
G=(L−(c+2d)H)/q. By the product rule the functional is

    Re (G g(r) + H r g′(r)).

The first three coefficients of g are a, ac/r and U/y with
U=ad+y F₂. By |F|≤1, the sum of squared moduli of all coefficients
of g is bounded by that for P. Subtracting the first three terms,
the tail from n=3 has squared norm at most E−|U|²/y² with

    E=(1−a²)(1+|c|²/y)+|d|²/y².

The squared norm of the functional on this tail is

    T=Σ_{n≥3}|G+nH|² yⁿ
     =y³/(1−y) (|G+(3+y/(1−y))H|² + y |H|²/(1−y)²).

The identity follows by summing the zeroth through second moments
of the geometric sequence. By Cauchy and Young, for any λ>0 the
tail contributes at most T/(4λ)+λ(E−|U|²/y²). To bound the remaining
term Re((G+2H)U)−λ|U|²/y², complete the square and use the distance
from the maximum point to the closed disk |U−ad|≤ab²y. This gives
the curvature cap

    Re a(G+c(G+H)) + T/(4λ) + λ E + y²|G+2H|²/(4λ)
      − λ/y² max(0, |conjugate(G+2H)y²/(2λ)−ad|−ab²y)².

The cap involves r only through y. Thus with rational b,λ,c,d and
rational quadrant endpoints, interval arithmetic covers each closed
arc. Both components of u are monotone in one quadrant. Use
|z|²=S²+D²+2SD Im(u), u/z=(S+D Im(u)−iD Re(u))/|z|² and bound the
absolute value in the distance term from below using integer square
root on the nonnegative lower end of its squared enclosure. The
floating proposals never enter the proof.

## Optimizing over all higher multiplier coefficients

There is no need to truncate the multiplier at degree two. Add
Σ_{j≥3} cⱼ(w/r)ʲ to P and prescribe arbitrary complex m=Σ cⱼ and
n=Σ j cⱼ. In q add m, and in the formula for G replace c+2d by
c+2d+n. The first three coefficients of the product do not change.
Increase E by

    (|m|² + |n−μm|²/σ²)/W,

where W=y³/(1−y), μ=3+y/(1−y), σ²=y/(1−y)². Indeed the choices

    cⱼ=(yʲ/W)(m + (j−μ)(n−μm)/σ²)

give the two prescribed moments and their sum of |cⱼ|²/yʲ is just
the displayed amount by the same geometric sequence moments. These
choices are minimal because any perturbation preserving both moments
is orthogonal to this sequence with weights 1/yʲ. The resulting P
converges past the closed unit disk. Thus the calculation keeps all
degrees of the Hardy multiplier with only two additional complex
parameters. The choice of the multiplier can depend on the evaluated
direction, including on y, since the estimate is pointwise.

## Fixed comparison

inverse_hardy_hint.py uses floating coordinate search to suggest
c,d,m,n,λ,b for arcs 112 and 269. The other two arcs use conjugated
parameters. No optimality or error assumption on this search is
needed. In inverse_hardy.py, arc checks use the listed fixed decimal
parameters, 64 equal subintervals in the original quadrant coordinate,
and both Cartesian coordinates of the moving unit direction.
inverse_center.py checks the stronger caps 4.3734 on arcs 112,141
and 2.2024 on arcs 269,492. Each reflected counterpart is tested on
its own intervals. The other 504 caps are unchanged.

For a trial common threshold and target, the center search looks
for a vertical offset satisfying the opposed constraints of arcs
112 and 269, then checks all 508 arcs by the exact unequal-endpoint
test. The final witness at .448602319615 has offset .0536560154153.
Only feasibility at this particular witness is claimed. This is
the shifted branch alone.

## Conditional combination

Run python3 -B inverse_hardy_cover.py for the complementary branch
at .448602319615. On all 258 interior cells contained in t≤3/40
the reflected single-anchor inequality in inverse_hermite.md applies
because the threshold remains below .449391691068. The remaining
904 interior cells pass the point and two-sided interpolation tests
without invoking the optional horizontal anchor fallback. All 73
strip intervals pass separately, paying for the other 350 cells.
The two branches now have the same target and threshold. The
remaining analytic assumptions are as in inverse_angular.md and the
analytic argument above, with the previously checked coefficient
bound. No Lean endpoint is claimed.
