# Rearranged growth with a uniform strict gap

OpenAI Codex. Informal analytic theorem. Suppose
$F(z)=z^p+O(z^{p+1})$ is analytic at most $p$-valent in the disk.
As in saturated_second.md the origin exhausts the zero count. Set
$g=F^{1/p}=z\exp L$, with $L(0)=0$. Rotate so $L'(0)=2s\ge0$.
Write $P(z)=-2\log(1-z)$ and $e=1-s$. Then $0\le e\le1$ and
for $n\ge1$,
$$ |\Re L_n-2/n|\le2n^2 e. \tag{1} $$
There is an absolute constant $c>0$ such that for $0<r<1$,
$$ \max_{|z|=r}\Re L(z)\le P(r)-c e r. \tag{2} $$
Neither constant deteriorates as the valence grows. The key point
is the headroom in the radial growth inequality, even for functions
that are not close to univalent roots.

## Star comparison

First dilate the input slightly, renormalizing the leading term.
It now extends beyond the unit circle. For $t=\log r$ let
$$ A(t,x)=\tfrac12\sup_{|E|=2x}
       \int_E(t+\Re L(e^{t+i\theta}))\,d\theta,
       \qquad 0\le x\le\pi. $$
Here sets are measurable on the angle circle, with angular length.
Write $A_0$ for the Koebe quantity with $L=P$. The latter uses the
centered arc and is harmonic in $(t,x)$ by direct integration.

The function $A$ is subharmonic for $t<0$. Here are details of
the star-function argument. Unless $L=0$, each maximizing set is
unique up to null sets and is a finite union of arcs with equal
endpoint heights by real analyticity. Merge adjacent arcs. To vary
$x$ by $h$ vary the half-length of one arc by $h$ and translate
each other arc by $h$. For sufficiently small $h$ this is admissible.
The integral on these arcs is harmonic jointly in $t,h$, by twice
differentiating each endpoint formula and using harmonicity in
$t,\theta$. It touches $A$ from below, giving the local submean
inequality. Continuity follows from boundedness on compact strips.
For $L=0$ the claim is immediate.

At $t=0$ the outward derivative of $A$ is at most $\pi$.
For $L\ne0$ differentiate on the maximizing set: the sets converge
in measure as $t$ tends to zero by continuity of the quantile and
absence of level sets of positive measure. The Cauchy–Riemann
equations give one half the integral of $d\arg g$ on $|g|>b$
at the appropriate threshold $b$. This integral before halving
is $2\pi$ times the angular average of the number of preimages of
$b e^{i\phi}$ in the disk. Indeed integrate the argument-principle
formula for $g-b e^{i\phi}$ in $\phi$. For a transverse threshold
the isolated singularities in the double integral are integrable
by a local change of coordinates. Then pass to every threshold
by continuity on the boundary integral side. The average is at
most one by summing over the $p$ rotational lifts of each target
for $F$. Transverse thresholds are dense. The case $g=z$ gives
derivative $x$. For Koebe the same derivative is exactly $\pi$
at every $0<x<\pi$, by the limiting integral of the Poisson kernel
over the centered arc.

Thus $D=A_0-A$ is superharmonic with nonnegative outward derivative,
vanishes on the angular sides by the mean value formula, and tends
uniformly to zero at $t=-\infty$. It is continuous up to the
corners by the integrability of the logarithmic singularity, or
the uniformly convergent integrated Koebe series. Hence $D\ge0$.
For instance add $\epsilon(t-T)$ on a strip $T\le t\le0$ to make
the derivative strictly positive, let $\epsilon\downarrow0$ first,
and then $T\to-\infty$. The same comparison works for a harmonic
minorant with zero outward derivative. Pass to the original function
on compact subdisks by taking the dilation to one.

## Fourier tests

For every even test function decreasing on $[0,\pi]$, the circular
integral against $\Re L$ is bounded above by that against $\Re P$.
This follows by summing centered arcs with nonnegative weights,
using the common zero mean for a constant term. In particular $s\le1$.
Both $\cos\theta\pm n^{-2}\cos(n\theta)$ are decreasing there since
$|\sin(n\theta)|\le n\sin\theta$. At radius $r$ these comparisons
give $|\Re L_n-2/n|r^n\le 2n^2er$. Let $r$ increase to one.

For later use, on every fixed closed subdisk
$$ L-P=U+iV,\quad U,V\text{ analytic with real coefficients},\quad
 U=O(e),\qquad V=O(\sqrt e)\quad(e\to0). \tag{3} $$
Indeed (1) gives the first estimate. For the second,
$H=e^{-L/2}=1-sz+\sum_{n\ge2}b_n z^n$ satisfies
$\sum (2n-1)|b_n|^2\le1-s^2\le2e$ over $n\ge2$ by
saturated_second.md. Thus $H=1-z+O(\sqrt e)$ locally uniformly,
and taking the normalized logarithm suffices.

## A quantitative starting circle

Take $0<a\le1/128$, and let $u=\Re L$, $u_0=\Re P$ on that
circle. Write $X=\cos\theta$, using probability angular measure.
There is a random variable $Y$ with the same distribution as $X$
comonotone with $u$, by assigning decreasing ranks (take $X$ for
constant $u$). Then
$$ \int_0^\pi D(\log a,x)\sin x\,dx
  =\pi\mathbb E(u_0X-uY). $$
This follows by integrating the centered decreasing rearrangement
in $x$ and reversing order. As a function of $X$, $u_0$ has
derivative at least $m=2a/(1+a)^2$. Take a primitive whose second
derivative is at least $m$, apply its tangent inequality at $X$
and cancel its equal expectations at $X,Y$. This gives
$\mathbb E[u_0(Y-X)]\le-m\mathbb E[(Y-X)^2]/2$.
Adding the difference of the two inputs and completing the square,
$$ \mathbb E(u_0X-uY)\ge ae-\mathbb E[(u-u_0)^2]/(2m). $$

On $|z|\le1/4$ the coefficient bounds for $H$ give
$|H-(1-z)|\le e/4+\sqrt{2e/3}/(16\sqrt{1-1/16})
\le .31\sqrt e$. Thus $|L-P|\le2\sqrt e$ there by the logarithm
series. By Cauchy and orthogonality,
$$ \mathbb E[(u-u_0)^2]\le 2e^2a^2+2e(4a)^4/(1-16a^2). $$
Consequently the preceding lower bound is at least $ae/3$.

## Propagation

For a desired radius $r$ take $a=r/128$. Use the harmonic
minorant with bottom values $D(\log a,\cdot)$, zero on the sides
and zero normal derivative at $t=0$. The comparison above applies
first to dilated inputs. Its value at $\log r$ is
$$ \sum_{k\ge1} c_k\sin(kx)
 \frac{r^k+r^{-k}}{a^k+a^{-k}},\qquad
 c_k=\frac2\pi\int_0^\pi D(\log a,y)\sin(ky)\,dy. $$
The bottom series is continuous with the correct values, for
example by the Poisson extension of the continuous odd data plus
a uniformly convergent reflected correction vanishing at the
bottom. Here $c_1\ge 2ae/3$ and $|c_k|\le k c_1$ by positivity.
The first multiplier is at least $1/128$, the others at most
$2/128^k$. Hence the minorant is at least
$c_1\sin(x)/256$. Dividing by $x$ and taking the limit at zero
proves (2) with $c=1/49152$, since shrinking top arcs converge to
the maximum in average. Finally remove the dilation.

Run python3 -B star_growth.py for the auxiliary rational inequalities.
The analytic comparison and all limiting arguments remain informal.
