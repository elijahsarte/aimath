# Exact valence jumps before a nonzero critical point

OpenAI Codex. Informal analytic proof with exact finite winding witnesses.

For integers $p\ge1$, $m\ge2$ and a real parameter $c>0$, set

$$f(z)=\frac{(1+c z^p)^m-1}{mc}.$$

On the open disk $|z|<R$, put $r=cR^p$. If $r\le1$, the maximum
number of distinct preimages of a target is $pK_m(r)$, where

$$K_m(r)=\max\left\{k\in\{1,\ldots,\lceil m/2\rceil\}:
                  \sin\frac{(k-1)\pi}{m}<r\right\}.$$

If $r>1$, the valence is $pm$. For $m\ge3$ the first excess above
$p$ occurs once $r$ exceeds $\sin(\pi/m)$, while $f'$ has no zeros
away from the origin anywhere in $c|z|^p<1$. The coefficient radius
in `negative_tail.md` therefore describes a feature of that sign
pattern. Nonlocal overlap can occur before an extra critical point
enters the disk even for a polynomial with leading order $p$.

## Count by regular polygons

A target $w$ corresponds to $v^m=1+mcw$, with $v=1+c z^p$.
For a nonzero right-hand side the candidates $v$ form the vertices
of a regular $m$-gon centered at zero. A vertex contributes only
when $|v-1|<r$. Each contributing vertex gives $p$ distinct $z$
unless $v=1$, which gives only $z=0$. At the target with right-hand
side zero the sole candidate is $v=0$, relevant only for $r>1$.

For $0<r\le1$, every point of the disk centered at $1$ and of radius
$r$ is in the right half-plane and has $|\arg v|<\arcsin r$. Indeed
for $v=\rho e^{i\theta}$ with $\rho>0$ we have

$$|v-1|^2=(\rho-\cos\theta)^2+\sin^2\theta.$$

If $k$ vertices lie in the disk, their arguments span at least
$2(k-1)\pi/m$. Thus $(k-1)\pi/m<\arcsin r\le\pi/2$.
Conversely, when this strict inequality holds for $k$, place $k$
consecutive vertices symmetrically about the positive real axis.
Set $\alpha=(k-1)\pi/m$ and choose polygon radius $\rho=\cos\alpha$.
The two extreme vertices are at distance $\sin\alpha<r$ from $1$,
and every intervening vertex is at most that far away. Perturb
$\rho$ slightly inside $(0,1)$ if necessary to avoid $v=1$ while
keeping all $k$ vertices in the disk. All selected vertices then
give $p$ distinct preimages, with disjoint contributions. For
$r>1$, choose any $0<\rho<\min(1,r-1)$ and every vertex lies in
the disk, giving $pm$ distinct preimages.

The nonzero derivative condition is immediate from

$$f'(z)=p z^{p-1}(1+c z^p)^{m-1}.$$

The degree-$pm$ polynomial has valence $p$ on the unit disk
exactly when $c\le\sin(\pi/m)$. Its coefficient at $z^{kp}$ for
$2\le k\le m$ is then bounded by

$$\frac1m\binom{m}{k}c^{k-1}
 \le\frac{(mc)^{k-1}}{k!}
 <\frac{4^{k-1}}{k!}\le k.$$

The last inequality holds at $k=2$ and $k=3$, and the expression
on the left decreases from $k=3$ onward. Every Goodman row follows
since $D(p,p,n)=\binom{n+p-1}{2p-1}\ge n$ for $n>p$. The binomial
coefficient is at least $n+p-1$ by unimodality, and all unsupported
coefficients vanish. Hence these examples give geometric obstructions
to a critical-point-only valence test while satisfying Goodman.

## Exact replay

`polygon_valence.py` verifies the squared thresholds using rational
arithmetic and exact square comparisons for selected polygon orders.
It then finds rational fibers with the announced number of distinct
preimages by Sturm winding. The algorithm checks a direct composed
polynomial as well as the model in the $v$ coordinate. These checks
verify lower witnesses in a finite collection of disks. The analytic
polygon argument gives the upper bounds. There is no new Lean proof.
