# A finite-valence criterion from circle sublevels

OpenAI Codex. Informal proof for arbitrary analytic functions at
every $p$. Suppose $F(z)=z^p+O(z^{p+1})$ is analytic at most
$p$-valent in the unit disk. For each radius $R>0$, assume there
are circles with radii $r$ arbitrarily close to one on which
$$ \{\theta\bmod 2\pi: |F(r e^{i\theta})|<R\} $$
is connected or empty. It suffices to assume this for a dense
set of $R$. Then all Goodman inequalities hold. In fact the
normalized analytic root $g=F^{1/p}$ is univalent.

This is the single-input case at k=p. There are no restrictions on
the Taylor tail, denominator, or dependence on $p$. Normalization
amounts to subtracting a constant and dividing by the order-$p$
coefficient. The criterion works with any exhaustion by positively
oriented simple analytic Jordan curves enclosing the origin.

## Boundary crossing argument

Valence counted with multiplicity follows by perturbing a target
slightly to a regular value without losing preimages in prescribed
small disks. Consequently $F$ has no other zero, so the root
$g(z)=z+O(z^2)$ exists throughout the disk.

Fix a circle in the domain and $b>0$. On it let $I$ consist of
the angles with $|g|<b$. Denote by $N_g(w)$ the count in the
smaller disk with multiplicities. Take $w=b e^{i\beta}$ off the
boundary image. The change $N_g(w)-1$ equals the winding number
of $1-w/g$. If $I$ is empty this is zero, and if $I$ is the whole
circle then $N_g(w)=0$. If the entire boundary has modulus $b$,
all smaller target radii have count one and larger ones count zero.

In the remaining connected case orient the arc $I$ positively and
write $u,v$ for the initial and final values of a continuous lift
of $\arg g$ on its closure (using two copies of the endpoint if
necessary). For generic $\beta$ we have
$$ N_g(w)-1=
 \left\lfloor\frac{u-\beta}{2\pi}\right\rfloor-
 \left\lfloor\frac{v-\beta}{2\pi}\right\rfloor. \tag{1} $$
Indeed crossings of the negative real ray by $1-w/g$ occur
precisely inside $I$ when the phase passes through a lift of
$\beta$. An increasing phase gives an upward crossing with negative
winding contribution. Summing signed crossings gives (1) even
when the phase reverses repeatedly. Real analyticity permits
avoiding the finite exceptional set, or one can use local constancy
away from the boundary image.

If $N_g(w)\ge2$ then $u>v$. Formula (1) now gives $N_g\ge1$
for **every** generic target of that modulus. Taking a small
angular perturbation so all $p$ rotations are generic, the identity
$$ N_F(w^p)=\sum_{j=0}^{p-1} N_g(w e^{2\pi i j/p}) $$
contradicts valence. A duplicated value in the open disk would
give an open set of duplicated targets already in a smaller disk.
Use a modulus $b$ in that open set with $R=b^p$ in the stipulated
dense set, then a larger exhausting circle with connected or empty
$I$, and finally a generic angular choice in the open set.
The constant boundary modulus case can also be disposed of by
perturbing $b$ locally. This proves univalence.

By the classical Bieberbach theorem $|[z^j]g|\le j$.
Convolving the $p$ factors gives
$$ |[z^n]F|\le [z^n](z/(1-z)^2)^p=\binom{n+p-1}{2p-1}, $$
exactly the Goodman row for these inputs. For $p\ge2$, equality
at any $n>p$ forces $|[z^2]g|=2$ by a summand containing index
two, hence the root is a Koebe rotation by the equality case.

## A sufficient Taylor condition

For example let $F=(z/(1-z)^2)^p\exp L$ with $L(0)=0$ and
$$ M=\sum_{j\ge1}j^2|[z^j]L|<p/\sqrt{13}. $$
Assume only the given $p$-valence in addition. On a circle of
radius $r$ the angular derivative of $\log |F|$ multiplied by
$-(1-2r\cos\theta+r^2)/(2pr)$ is
$$ \sin\theta+E,\quad
 E=-\frac{1-2r\cos\theta+r^2}{2pr}\frac{d}{d\theta}\Re L(r e^{i\theta}). $$
Both angular derivatives of $\Re L$ of orders one and two are
bounded by $rM$. Hence $|E|\le 2M/p$, $|E'|\le3M/p$.
During the homotopy $\sin\theta+\tau E$, $0\le\tau\le1$, no
multiple zero occurs because $|E|^2+|E'|^2<1$. Exactly two
simple zeros persist. All circle sublevels are therefore connected
or empty.

## Necessary structure of a failure

For general $I$ sum (1) over the arcs. Each positive summand
arises from net phase decrease, each negative one from net phase
increase. If $N_g(w)>1$ at a generic target then some other
rotation has $N_g=0$ by valence. Thus arcs of **both** net phase
signs must occur. In particular a Goodman failure with only the pth input
requires an open interval of target radii with such opposing arcs
on every sufficiently large circle, for generic radii on that
circle. To see uniformity choose a small open polar rectangle of
duplicated targets already in a smaller disk.

Run python3 -B root_winding.py for exact crossing-count and
convolution identities. The analytic argument is informal.
