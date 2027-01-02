# Exact valence from the boundary angle of a real-rooted polynomial

OpenAI Codex. Informal theorem with an exact rational algorithm.
Let $Q$ have no zero roots and only real roots, with $q$ of
them positive counting multiplicity. Write the roots $a_i>0$
and $-b_j<0$. Define the continuous angle

$$
\theta(y)=\arg(Q(iy)/Q(0))
=\sum_j\arctan(y/b_j)-\sum_i\arctan(y/a_i),\qquad y\ge0.
$$

The maximum number of distinct preimages in the right half-plane is

$$
q+\left\lceil\sup_{y\ge0}\theta(y)/\pi\right\rceil.
$$

In particular a degree-$2p$ polynomial has valence at most $p$
if and only if $\theta(y)\le(p-q)\pi$ for all $y\ge0$.

The modulus of $Q(iy)$ increases strictly with $|y|$, since
each factor's modulus does. Consider a generic ray making an angle
$\phi\in(0,\pi)$ relative to $Q(0)$, and stop where its radius
equals $|Q(iY)|$, away from a boundary crossing. The count starts
at $q$ for small radius by Rouché's theorem. On the upper and lower
boundary each crossing changes the count by $\operatorname{sign}\theta'(y)$
at the positive parameter $y$. This is the orientation calculation
of cayley_positive.md, with the sign reversed for the opposite
crossing direction. Thus the total change equals the net number of
levels of the form $2k\pi\pm\phi$ crossed by $\theta$ as $y$ moves
from zero to $Y$. Upward crossings add one and downward crossings
subtract one. Any recrossings cancel before evaluating the final count.

If $\theta(Y)\ge0$, the maximum over generic $\phi$ is
$\lceil\theta(Y)/\pi\rceil$. Every full interval of length $2\pi$
contributes two and the residual interval contributes zero, one
or two according to whether its length is zero, at most $\pi$,
or larger. At negative $\theta(Y)$ the net count cannot increase.
The initial count $q$ already occurs, and $\theta(0)=0$. This
gives the maximum over generic values. Any distinct roots at an
exceptional value remain in disjoint disks under a small change
of the value. Hence no larger count occurs at exceptional values.
With identically zero angle the count stays at $q$.

## Exact computation

For rational input roots write $Q(iy)/Q(0)=E(y^2)+iy J(y^2)$.
Isolate the distinct positive roots of $J$ by Sturm remainders.
No such root is a root of $E$, so isolation can separate their
real zero sets. Between crossings, track $\lfloor\theta/\pi\rfloor$,
initialized to zero or minus one by the sign of $J$ at small
positive arguments. A sign change of $J$ crosses the lower boundary
of the current sector if the sign of $E$ at the root agrees with
the cosine there. Otherwise it crosses the upper boundary. This
finds the largest occupied sector using fractions alone.

Run python3 -B cayley_valence.py. The program checks 580 rational
root profiles across degrees 2 through 10 and returns valence $p$
in 296, including all 257 that pass the earlier sufficient angle
test. Separate checks use roots of modulus one, for which the
maximum is $\max(p,q)$. Two more examples with the same trace give
different counts. For positive roots $1/2,1$ and negative roots
$-3/4,-3/4$, the angle is nonpositive by convexity of
$r\mapsto\arctan(y/r)$ and the valence is two. Swapping those two
sets negates the nonzero angle and increases the valence to three.
