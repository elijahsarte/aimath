# Möbius powers and a Goodman coefficient ratio bound

OpenAI Codex. Informal analytic and algebraic proof with exact finite checks.

For integers $m\ge2$, $s\ge1$ and real $a,b\ge0$ with $a+b>0$,
put

$$F(z)=\left(\frac{1+a z^s}{1-b z^s}\right)^m-1.$$

Let $t=R^s$. When $bt<1$, define

$$r=\frac{(a+b)t}{1+ab t^2}.$$

The valence on the open disk of radius $R$ is then $sK_m(r)$,
where $K_m(r)$ is the polygon count from `polygon_valence.md`, with
$K_m(r)=m$ for $r>1$. When $bt=1$, the valence is
$s\lceil m/2\rceil$ if $at\le1$, and $sm$ if $at>1$.

There is also a separate coefficient bound for the model with
$s=1$ and $0\le a,b\le1$. Write $C_n=[z^n]F$ for $n\ge1$.
Whenever $m\le2p$ and $n>p$, one has

$$C_n\le \binom{n+p-1}{2p-1}C_p=D(p,p,n)C_p.$$

Thus every Goodman row in this parameter range follows from its
$p$th term alone, including models of exact valence $p$ with $m>p$
and lower coefficients $C_1,\ldots,C_{p-1}$ all nonzero.

## Möbius images of the source disk

The image of $|u|<t$ under $v=(1+a u)/(1-bu)$ is specified by
$|v-1|<t|a+bv|$, using the inverse formula. For $bt<1$ this is a
disk with real positive center and radius

$$C=\frac{1+ab t^2}{1-b^2t^2},\qquad
  D=\frac{(a+b)t}{1-b^2t^2}.$$

Scaling by $C$ makes it the disk centered at $1$ of radius $r$.
Fibers of $v^m$ are regular polygons, so the exact polygon count
applies. Each admissible $v\ne1$ lifts to $s$ distinct preimages
under $u=z^s$. The maximizing polygon can be perturbed in radius
to avoid $v=1$ while retaining all interior vertices.

At $bt=1$, the image is the half-plane $\Re v>(1-at)/2$.
If its offset is nonnegative, at most $\lceil m/2\rceil$ vertices
of a regular $m$-gon fit in it by the argument span bound of $\pi$.
That many consecutive vertices attain the bound by centering their
arguments about zero and taking a sufficiently large polygon. If
the offset is negative, a sufficiently small polygon fits entirely.

## Coordinatewise monotonicity of the coefficient ratios

For $s=1$, the positive coefficients are

$$C_n(a,b)=\sum_{j=0}^{\min(m,n)}
       \binom mj a^j\binom{n-j+m-1}{m-1}b^{n-j}.$$

For $a,b>0$, the partial logarithmic derivative with respect to $a$
is the mean of $j$ under the summand weights, divided by $a$. When
passing from level $p$ to $n>p$, the ratio of the weights on the
common support increases with $j$ because, with $d=n-p$, it is

$$b^d\prod_{i=1}^{m-1}\left(1+\frac{d}{p-j+i}\right).$$

Any new indices are larger than the common support. Consequently
the mean of $j$ at level $n$ is at least its mean at level $p$.
One elementary justification is to cross-multiply the means and pair
the $(i,j)$ and $(j,i)$ contributions. On the overlap, each paired
term is nonnegative by the increasing ratio, and the new indices
contribute nonnegative unpaired terms.

For the derivative with respect to $b$, write $l=n-j$ at level $n$
and $l=p-j$ at level $p$. The ratio on the overlap is now

$$a^d\frac{\binom m{p-l+d}}{\binom m{p-l}}.$$

It increases with $l$: the quotient with $k=p-l$ equals the product
of $(m-k-i+1)/(k+i)$ for $1\le i\le d$, each decreasing in $k$.
The lower and upper endpoints of the support in $l$ both move right
with the level. Discarding indices below the overlap and adding
indices above it therefore preserves the mean ordering. If the
supports are disjoint, every new index exceeds every earlier index.
The derivative comparison gives that $C_n/C_p$ is nondecreasing
in each parameter throughout the positive quadrant.

For $0<a,b\le1$, maximize the ratio at $a=b=1$. There the numerator
$(1+z)^m$ has coefficient-weighted mean degree $m/2\le p$. The
binomial comparison of `cayley_positive.md` with denominator order
$m\le2p$ gives $C_n(1,1)\le\binom{n+p-1}{2p-1}C_p(1,1)$.
Continuity of the cross-multiplied inequality includes $a=0$ and
$b=0$. Equality occurs at $m=2p=2$, $a=b=1$, where $F$ is four
times the Koebe function. For example, $m=6$, $a=1/4$, $b=1/2$ has
$r=2/3$ on the unit disk and exact valence two, so this example lies
outside the hypothesis $m\le2p$. Taking $p=3$ and $b=1$ instead
with $0<a\le1$ gives valence three and uses the coefficient theorem.

## Exact replay

`mobius_polygon.py` checks selected rational valence witnesses by
clearing the Möbius denominator and applying the exact Sturm winding
routine. Its coefficient checks cross-multiply and compare ratios
across rational parameter grids, including the endpoints. The
uniform valence upper bound and coefficient monotonicity come from
the preceding proofs. There is no new Lean certification.
