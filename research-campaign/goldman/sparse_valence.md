# Exact finite valence of sparse binomials

OpenAI Codex. Informal theorem with exact rational checks.
For $N\ge3$ and $1\le p<N$, the polynomial $z-a z^N$ is at most
$p$-valent on the open unit disk precisely when $|a|\le1/M_{N,p}$,
where

* $M_{N,1}=N$.
* For $2\le p\le\lfloor N/2\rfloor$, $M_{N,p}$ is the maximum of
  $|\sin(N\theta)/\sin\theta|$ on
  $[(p-1)\pi/N,(p-1/2)\pi/N]$.
* For $p>N/2$, $M_{N,p}=1$.

For example $M_{4,2}=\sqrt{32/27}$ and $M_{5,2}=5/4$.
Each sparse binomial in the theorem satisfies every Goodman
row. It has only the coefficient at $N$ to check, and its
modulus is at most one, whereas the weight at $1$ is at least
two by the factorial comparison in nonlift_dense.md. For each
$p\ge2$, taking $N=2p$ gives a nonempty interval of exact
valence $p$ with $N-1>p-1$ distinct disk critical points.

## Two roots on the unit circle at the minimum

Minimize $|a|$ for which there is a fiber with at least $p+1$
roots counted with multiplicity in the closed disk. The minimum
exists by compactness, since $a=1$ works at the zero fiber, the
target stays bounded, and limits of tuples preserve their
multiplicities. Divided differences of the first two nodes give
$|a|\ge1/N$. If the minimum were attained with every chosen node
interior, scaling the fiber coordinates outward would reduce
$|a|$. If there were exactly one boundary node $z_1$, perturb
$a$ to smaller modulus and set the new target to
$z_1-a z_1^N$. The other roots in the open disk persist in
disjoint small circles by Rouché's theorem, contradicting
minimality. Thus at least two chosen nodes are on the circle,
possibly repetitions. The case $p=1$ follows already from
the first divided difference and a boundary critical point,
so take $p\ge2$ below.

Normalize the two nodes to $e^{i\theta},e^{-i\theta}$ with
$0\le\theta\le\pi/2$, by rotation and using their shorter arc.
Set $A=\sin(N\theta)/\sin\theta$ and
$B=\sin((N-1)\theta)/\sin\theta$, with continuous values at zero.
The divided difference requires $aA=1$ in the rotated frame.
The remaining $N-2$ possible roots are the zeros of the quotient

$$
H(w)=\frac{w^N-Aw+B}{w^2-2w\cos\theta+1}.
$$

At $\theta=0$ this is the polynomial with coefficients
$N-1,N-2,\ldots,1$ in increasing degree. Its product with
$1-w$ is $(N-1)-\sum_{j=1}^{N-1}w^j$. A zero of $H$ in the
closed disk would force equality in the triangle inequality
with all $w^j=1$, so $w=1$, where $H$ is positive. Therefore
repeating the boundary node cannot work for $p\ge2$.

The minimum of $|a|$ is now the reciprocal of the largest
$|A|$ for which $H$ has at least $p-1$ closed-disk roots and
$A\ne0$. Rotation handles the argument of $a$. At the minimum
there can be no such tuple entirely inside the disk, by
the same scaling argument. Above it the minimizing fiber
scales into the open disk and gives at least $p+1$ distinct
roots after a small regular change of the target.

## Counting the residual roots

When $A B\ne0$ and $0<\theta\le\pi/2$, any unit root of the
numerator satisfies $|Aw-B|=1$, which determines $\Re w$.
The two known unit roots are the only candidates. Both are
simple since $|A|<N$ at every such positive $\theta$, by the
geometric sum of $N$ unit phases. Thus $H$ has no unit roots,
and its interior count is constant between the zeros of
$A$ and $B$.

At $\theta_0=k\pi/N$ with $1\le k<N$, all numerator roots
lie on the unit circle since $A=0$ and $B=(-1)^{k+1}$.
Differentiation at each root gives
$(\log |w|)'=(\Re w-\cos\theta_0)/\sin\theta_0$.
Indeed $w^N=-B$, $A'=-NB/\sin\theta_0$ and
$B'=A'\cos\theta_0$, the last by differentiating the equation
at the known unit roots and taking real parts. Of the $N$
roots, exactly $k-1$ are strictly inside the shorter arc
from $e^{-i\theta_0}$ to $e^{i\theta_0}$ through one. The two
endpoints are divided out. Thus the residual count immediately
to the left is $k-1$, and immediately to the right is
$N-k-1$.

Between the angular zeros at $k\pi/N$ and $(k+1)\pi/N$ is the
zero of $B$ at $k\pi/(N-1)$, for $1\le k\le N-2$. At such
an angle $|A|=1$ and the numerator is $w(w^{N-1}-A)$, so all
residual roots are in the closed disk. On the first part
before that midpoint in the zero sequence the interior count
is $N-k-1$, and on the second part it is $k$. The interval
before $\pi/N$ has zero interior roots by continuation from
$\theta=0$. Only portions in $[0,\pi/2]$ enter the minimization.

## Maximizing the available angle

On each wave between zeros of $A$, $\log |A|$ is strictly
concave in $[\pi/N,\pi/2]$. Its second derivative is
$-N^2/\sin^2(N\theta)+1/\sin^2\theta<0$.
At $\theta=k\pi/(N-1)$ the logarithmic derivative is
$(N-1)\cot\theta\ge0$. Therefore the part preceding that
angle contributes at most one. The part after that angle
is available only for $k\ge p-1$. If $2\le p\le N/2$, the
earliest such wave contains its peak after the zero of $B$
and before its midpoint $(p-1/2)\pi/N$, where the numerator
has modulus one and the logarithmic derivative is negative.
Any later wave starts at angle at least $p\pi/N$, and its
envelope $1/\sin\theta$ is strictly below the value at the
earlier midpoint. This gives the displayed formula.
For $p>N/2$ there are no available second parts below
$\pi/2$, except angles already contributing at most one.

The maxima are strictly decreasing with $p$ through
$\lfloor N/2\rfloor$, by the same comparison of the next wave
with the midpoint of the previous wave. Also $M_{N,1}=N$
is strictly larger than the maximum in the first nontrivial
wave because its angle is positive. Thus choosing
$1/M_{2p,p-1}<|a|\le1/M_{2p,p}$ yields exact valence $p$,
as asserted. The derivative roots are interior since
$|a|>1/N$, and their number excludes approximation by
degree-at-most-$p$ polynomial lifts as in nonlift_dense.md.

## Exact checks

Run python3 -B sparse_valence.py. It checks the quotient
polynomial and the residual root count on rational cosine
parameters, using the winding replay. It isolates the
pertinent derivative roots of the Chebyshev polynomials by
Sturm variations, with directed rational bounds on each peak.
It also proposes values just beyond the thresholds by floating
point and certifies those fiber counts by exact winding alone.
The analytic proof is informal.

The replay checked 256 residual root profiles, isolated 49 peak
values, and confirmed 25 near-threshold violating fibers for the
stated valence upper bounds.
