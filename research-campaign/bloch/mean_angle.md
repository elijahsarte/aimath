# Jensen control of the crossing logarithm

Keep bezier.md's hypotheses, rational projections and pruning. For each
tier in a bin, form coefficientwise maxima $c_0,c_1,c_2$ of zero and
the upper numerator minus denominator in the Bernstein basis, over all
candidate first activation words of that tier. Divide the integer
coefficients by DEN. Then the projection excess over one, clipped at zero,
is bounded by $P(s)/(m+w^2)$, where $P$ has those three coefficients,
$m=M^2$, $w=a+(b-a)s$ and $0\le s\le1$. This holds pointwise even if
different words lead inside one bin. If absent, the tier has zero cost.

Let $W$ be the integral on this unit interval of weight $m/(m+w^2)$,
and $E$ the weighted integral of projection excess. Concavity of
$\operatorname{acosh}$ on $[1,\infty)$ gives integrated cost at most
$W\operatorname{acosh}(1+E/W)$. This perspective is increasing in
both arguments by concavity and the zero value at 1. The prior bin
bound gives $W\le W_+=m/(m+ab)$. Also
$$
E \le m\int_0^1 P(s)(m+w^2)^{-2}\,ds.
$$
The second derivative in $w$ of the reciprocal square is
$4(5w^2-m)/(m+w^2)^4\ge-4/m^3$. Its chord plus
$(b-a)^2/(2m^3)$ is therefore an upper bound. The Bernstein basis
integrated against $1-s$ has weights $(3,2,1)/12$, and against $s$
has the reversed weights. This proves the formula in mean_projection
for $1+E_+/W_+$. Taking the smaller of this and the uniform projection
bound is valid because both costs use the same $W_+$ factor.
The Jensen estimate alone need not bound the pointwise projection.

Run python3 -B research-campaign/bloch/mean_angle.py. As before the
scalar matrix tests use exact arithmetic, now at the tightened constants
1.500603 and 3.000001. The conditional upper candidate is .471861432018.
No new proof of the deformation assumptions is claimed.
