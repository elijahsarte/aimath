# Analytic multipliers with nonnegative hook coefficients

OpenAI Codex. Informal extension of [centroid_second.md](centroid_second.md).

For an analytic function $H$ with $H(0)=1$, write
$$K_H(z,y)=\frac{H(z)/H(-y)-1}{z+y}.$$
Suppose $H$ and $1/H$ are analytic on a neighborhood of the closed
disk, $K_H$ has nonnegative Taylor coefficients in both variables,
and $H(1)/H(-1)\le2$. Suppose also that $0\le c<1$ and $\deg P\le p$.
Then **all Goodman rows hold** for any at most $p$-valent function
in the disk satisfying
$$ F'(z)=\frac{P(z)H(z)}{(1-z)^{2p+1}(1-cz)}.$$

Taking $z=0$ or $y=0$ shows that $H(z)$ and $1/H(-y)$ have
nonnegative coefficients. The class of functions with the kernel
sign condition is closed under multiplication by
$K_{AB}=K_A+A(z)K_B/A(-y)$.
In particular one can take
$$H(z)=e^{\lambda z}\frac{\prod_i(1+b_i z)}{\prod_j(1-d_j z)},
\qquad e^{2\lambda}\prod_w\frac{1+w}{1-w}\le2,$$
where $\lambda\ge0$ and $w$ runs through all $b_i,d_j\in[0,1)$
with multiplicities. Each numerator factor contributes kernel
$b_i/(1-b_i y)$, each reciprocal denominator factor contributes
$d_j/(1-d_j z)$ and the exponential contributes a series in $z+y$
with nonnegative coefficients. Thus any number of further aligned
exterior poles is allowed under the ratio condition. The separately
specified pole $1/c$ remains unrestricted outside the disk.

## Proof

The entire convex combination argument of centroid_second.md
applies to this $H$. The kernel sign hypothesis gives positivity
for $Q=H/(1-cz)$ as well. The evaluation of $K_m(\theta)$ term
by term in $h_j=[z^j]H$ remains valid by absolute convergence,
including $\theta=0$. Thus writing
$X=H(1)$, $\alpha=H'(1)/X$, $t=k/p$, $\theta=(1-t)/(1+t)$ and
$Y=1/H(-\theta)$, it suffices to show
$$XY\max\left(1,\frac{1+t}{1+2\alpha}\right)\le2.$$
This has a short proof even without the product assumption.
Nonnegativity gives $1\le X\le2$ and $XY\le2$.
It also gives $\alpha\ge(X-1)/X$, so $X\le1+2\alpha$.
Finally $1/H(-v)$ is convex on $[0,1]$ by its coefficient signs.
Hence
$$XY\le X(1-\theta)+2\theta\le X(1+\theta).$$
Multiply by $1+t=2/(1+\theta)$ to finish.

## A nonreal pair of zeros

Take $a=1/5$, $d=1/10$ and
$H=(1+az)(1+dz+d^2z^2)$. Here $H(1)/H(-1)=333/182<2$,
and two zeros are nonreal. The coefficients of
$1/(1-dy+d^2y^2)$ are $d^n$ times the periodic sequence
$1,1,0,-1,-1,0$ by the geometric series.
The coefficients of $Y(y)=1/H(-y)$ are therefore at least $a^n$:
after dividing by $a^n$ the initial 1 is followed by blocks whose
first positive term dominates both subsequent negative terms at
ratio $d/a=1/2$. The three coefficients of $K_H$ in powers of $z$
are
$$ (Y(y)-1)/y,\qquad
ad\,Y(y)+\frac{d^2}{1-dy+d^2y^2},\qquad ad^2Y(y).$$
All are coefficientwise nonnegative since $ad\,a^n\ge d^2 d^n$.
This example also permits a further factor $1/(1-z/25)$ because
$(333/182)(26/24)<2$.

Run python3 -B centroid_hooks.py for 5,040 exact rational rows and
kernel checks, including the nonreal pair and ten additional poles.
The signs of all orders in the example follow from the informal
proof above. No Lean verification of these claims is asserted.
