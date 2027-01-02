# Exact valence at the first critical radius of a negative tail

OpenAI Codex. Informal analytic proof with a separate exact finite replay.

Let $p\ge1$ and let

$$f(z)=z^p-\sum_{j>p}a_jz^j,\qquad a_j\ge0,$$

be analytic in the open disk of radius $L>0$. Write
$S(r)=\sum_{j>p}j a_j r^{j-p}$ for $0<r\le L$, allowing an
infinite sum at $L$. The open disk of radius $r$ has valence
exactly $p$ if and only if $S(r)\le p$. Here valence is the maximum
number of distinct preimages of one value. If $S(r_*)=p$ at an
interior radius $r_*<L$, put

$$g=\gcd\bigl(\{p\}\cup\{j:a_j>0\}\bigr).$$

For every radius sufficiently close to and larger than $r_*$, the
valence is exactly $p+g$. Every larger disk in the domain therefore
has a fiber with at least $p+g$ distinct preimages.

The sufficient coefficient bound for starlikeness belongs to the
classical negative-coefficient setting. The argument below counts the
critical fiber and determines the exact valence just above its first
critical radius. [Aouf, *On certain classes of p-valent functions with negative coefficients*, Theorem 1](https://www.academia.edu/102191262/Aouf_On_certain_classes_of_p_valent_functions_with_negative_coefficients).

## Valence up to the critical circle

Set $Q(z)=\sum_{j>p}a_jz^{j-p}$, $B(t)=Q(t)$ and $C(t)=tQ'(t)$.
If $S(r)\le p$, then $S(t)<p$ for $0<t<r$ whenever the tail is
nonzero. The zero tail gives $f=z^p$ directly. Since
$pB(t)+C(t)=S(t)$, we have $B(t)<1$ and

$$\Re\frac{zf'(z)}{f(z)}
 \ge p-\frac{C(t)}{1-B(t)}=\frac{p-S(t)}{1-B(t)}>0,
 \qquad |z|=t.$$

The boundary path $f(te^{i\theta})$ has strictly increasing
argument and makes $p$ full turns because $1-Q$ has no zero in the
closed disk. For a nonzero target off the path, its winding number
is the signed number of crossings of the ray that starts at the
target and runs radially away from zero. The full radial half-line
from zero has exactly $p$ intersections, all with positive sign
when counted by parameter. The argument principle therefore gives
at most $p$ roots inside the circle. If a target in the disk of
radius $r$ had more than $p$ preimages, one could enclose them with
a circle of radius $t<r$ avoiding its discrete fiber. The zero
target has only the preimage zero. Small regular targets give
exactly $p$ preimages near zero by Rouché's theorem.

## Closed fibers at the critical radius

If $S(r)>p$, the continuity and strict increase of $S$ on $(0,r)$
give a unique $r_*<r$ with $S(r_*)=p$. The intermediate value
argument also applies at $r=L$ by monotone convergence. For the
rest of the proof normalize by $P(x)=r_*^{-p}f(r_*x)$ and set
$b_j=a_jr_*^{j-p}$, $B=\sum_j b_j$, $d=1-B>0$, and
$h=\gcd\{j-p:b_j>0\}$. Then $P$ is analytic on a neighborhood
of the closed unit disk and $P(\zeta x)=\zeta^pP(x)$ whenever
$\zeta^h=1$. The derivative is

$$P'(x)=x^{p-1}\left(p-\sum_j j b_j x^{j-p}\right).$$

On the boundary the triangle equality gives $P'(x)=0$ exactly
when $x^h=1$, since $\sum_j j b_j=p$. Their critical values
are $d x^p$. There are $h/g$ such values, where $g=\gcd(p,h)$,
and each has $g$ boundary critical preimages. At $x=1$ the
derivative vanishes simply, since
$P''(1)=-\sum_j j(j-p)b_j<0$. Rotation proves the same at all
boundary critical points.

On $|x|=1$ we have $|P(x)|\ge d$. Equality implies
$\sum_j b_jx^{j-p}=B$, by equality in both triangle bounds.
Every occupied term then has $x^{j-p}=1$. Therefore the entire
boundary fiber of $d$ consists of the $g$th roots of unity, all
double. Rotation gives the other critical fibers. For real $0<y<d$,
Rouché's theorem gives exactly $p$ roots of $P(x)=y$ inside the
unit disk. At $y=d-\epsilon$, the roots near $1$ are real and on
opposite sides of $1$ for sufficiently small positive $\epsilon$,
because $P'(1)=0$ and $P''(1)<0$. The $g$ boundary double roots
each supply one root inside by rotation. By root continuity the
critical fiber has exactly $p-g$ interior roots counted with
multiplicity, since all other roots stay away from the boundary.
Thus every critical target has closed-disk multiplicity $p+g$.

For any other target, every boundary preimage $x$ is regular. On
the circle the same real-part estimate as above gives
$\Re(xP'(x)/P(x))>0$ at every regular boundary point. Indeed if
$\sum_j b_jx^{j-p}\ne B$ then its distance from $1$ is strictly
greater than $1-B$, and $\sum_j(j-p)b_j>0$. At a regular
boundary preimage of $y$, the local inverse $x(t)$ through $x$
with $P(x(t))=ty$ has

$$\frac{d}{dt}\log|x(t)|\bigg|_{t=1}
 =\Re\frac{P(x)}{xP'(x)}>0.$$

For $t<1$ close to $1$, every boundary preimage moves inside, and
every interior root persists with its multiplicity in a small
interior neighborhood. Argument principle counts on a circle
strictly inside the unit disk give at most $p$ interior roots
with multiplicity. Hence any noncritical target has closed-disk
multiplicity at most $p$, including the target zero.

## Valence immediately above the critical circle

For any radius $R>1$ within the normalized domain, small regular
perturbations of $d$ split all $p+g$ roots into distinct preimages
inside $|x|<R$. To bound the valence above, suppose radii tending
to $1$ admitted fibers of at least $p+g+1$ distinct preimages.
By compactness, take a subsequence along which that many chosen
preimages converge to points in the closed unit disk. Their targets
converge to a common value. Rouché's theorem on small disjoint
circles around the limiting preimages bounds the number converging
to each point by its multiplicity in the limiting fiber. This
would force a closed-unit-disk fiber of multiplicity at least
$p+g+1$, which the preceding counts exclude. This proves the
one-sided local valence formula and the failure of $p$-valence on
any larger disk.

## Goodman consequence and replay

For the unit disk, at most $p$-valence in this family implies
$a_n\le p/n$ for every $n>p$. Each coefficient bound is sharp
on the binomial with sole tail coefficient $a_n=p/n$. The Goodman
right-hand side is $D(p,p,n)=\binom{n+p-1}{2p-1}\ge1$ because
all earlier coefficients except the leading one vanish. The same
conclusion holds if rotating the argument and normalizing the
leading term puts the series into this form.

`negative_tail.py` checks normalized multivariate rational tail
profiles, divides out the exact boundary factor $(x^g-1)^2$, and
uses the existing exact Sturm winding algorithm for root counts.
It also verifies a square-free nearby fiber of cardinality $p+g$
on a rational enlargement of the unit disk for each profile. These
are finite checks of the fiber calculation. The analytic proof,
including the uniform upper bound, has no new Lean certification.
