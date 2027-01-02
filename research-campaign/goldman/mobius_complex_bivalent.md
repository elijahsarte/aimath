# Goodman for all bivalent complex Möbius powers

OpenAI Codex. Informal proof and separate exact rational checks.

Let $A,B$ be complex with $|A|,|B|\le1$ and let $m\ge2$. If

$$F(z)=\left(\frac{1+Az}{1-Bz}\right)^m-1\qquad(C_n=[z^n]F)$$

has valence at most two in the open unit disk, then for all $n>2$,

$$|C_n|\le\frac{n(n^2-4)}3|C_1|+\frac{n(n^2-1)}6|C_2|.$$

The results in `mobius_complex_quartic.md` cover $m\le4$ and
the rows $3\le n\le5$ of every degree. It remains to handle
$m\ge5$ and $n\ge6$. The constant case $A+B=0$ is immediate.

## A coefficient majorant

Rotate the argument to make $B=b\ge0$. Let $c=A+B$, $u=|c|>0$,
$q=\sin(2\pi/m)$ and $w=(m-1)u$. The polygon valence criterion
gives $b<1$ and $u\le q|1-b^2+bc|$. In particular

$$u\le \frac{q(1-b^2)}{1-qb},\qquad w\le2\pi.$$

The second estimate is proved in `mobius_complex_quartic.md`.
Expanding the positive model

$$G(z)=\left(1+\frac{uz}{1-bz}\right)^m-1,
   \qquad Z_n=[z^n]G,$$

shows $|C_n|\le Z_n$, $Z_1=|C_1|$ and
$Z_2/Z_1=b+w/2$. We first prove

$$Z_n\le\binom{n+1}{3}Z_2\qquad(n\ge2).$$

If $u\ge b$, then $G=((1+(u-b)z)/(1-bz))^m-1$ has nonnegative
Möbius parameters in $[0,1]$ because $u\le|A|+b\le1+b$.
Its polygon ratio $u/(1-b^2+bu)$ is at most $q$, so it is at
most bivalent. The result follows from `mobius_all_degrees.md`.

If $0<u<b$, all $Z_n$ for $n\ge1$ are positive. Differentiating
the generating function and comparing coefficients gives

$$(n+1)Z_{n+1}=[mu+(2b-u)n]Z_n-b(b-u)(n-1)Z_{n-1}.$$

For the first step, $Z_3/Z_1\le b^2+bw+w^2/6$, and
$Z_2/Z_1=b+w/2$. The inequality
$b^2+bw+w^2/6\le4(b+w/2)$ holds on $0\le b\le1$,
$0\le w\le44/7$: the difference is concave separately in each
variable and nonnegative at the four corners. Thus $Z_3/Z_2\le4$.
For $n\ge3$, inductively assume $Z_n/Z_{n-1}\le(n+1)/(n-2)$.
The recurrence bounds $(n+1)Z_{n+1}/Z_n$ by

$$[1-\delta(\delta+u)]n+mu+4b(b-u)-\frac{6b(b-u)}{n+1},
\qquad \delta=1-b.$$

Subtracting this upper bound from $(n+1)(n+2)/(n-1)$ gives at
least

$$4\delta(1+b)-(m-4b)u+\sqrt{24\delta(\delta+u)},$$

using $n\delta(\delta+u)+6/(n-1)\ge\sqrt{24\delta(\delta+u)}$.
To show this is nonnegative, put $v=u/\delta$ and
$V=q(1+b)/(1-qb)$. On $[0,V]$ the function
$(m-4b)v-4(1+b)-\sqrt{24(1+v)}$ is convex and negative at
zero. At $V$, its value is $(m-4/q)V-\sqrt{24(1+V)}$ because
$1+b(1+V)=V/q$. If $mq\le4$ this is nonpositive. Otherwise
use $V\le2q/(1-q)$ and the increasing function $V^2/(1+V)$.
It suffices that

$$m\sin(2\pi/m)\le4+\sqrt6\cos(2\pi/m).$$

This scalar inequality is proved below. The induction gives the
one-step comparison $Z_{n+1}/Z_n\le(n+2)/(n-1)$ and hence the
binomial bound on $Z_n$.

## The possible phase loss is smaller than the first term

Let $s=|C_2/C_1|=|b+(m-1)c/2|$ and $D=64/35$. We claim that
$b+w/2-s<D$. Otherwise $b$ and $w/2$ are both at least $D/2$ by
the reverse triangle inequality. Put $t=w/2$. Then

$$(m-1)\Re(b\overline c)=s^2-b^2-t^2
 \le 2(b-D)t+D^2-2Db\le-Db,$$

where the last step uses $b<D$ and $t\ge D/2$. Squaring the
valence inequality $u\le q|1-b^2+bc|$ and using $u\ge D/(m-1)$
now implies, with $E=1-b^2\in(0,201/1225]$,

$$\frac{D^2}{(m-1)^2}(q^{-2}-1)
          \le E^2-\frac{D^2}{m-1}E.$$

For $m\le21$ the right side is negative since
$(m-1)(201/1225)<D^2$. For $m\ge22$, $q\le2\pi/m$ and
$\pi^2<10$ give a lower bound on the left of
$D^2(1/40-1/441)>(201/1225)^2$, again impossible.
This proves the claimed phase-loss bound.

For $n\ge6$, the ratio of the first Goodman weight to the second
is $2-6/(n^2-1)\ge D$. Thus the majorant bound gives

$$|C_n|\le D(2,2,n)Z_2
 \le D(2,2,n)|C_2|+D(2,1,n)|C_1|.$$

## Proof of the scalar sine inequality

Let $x_0=2\pi/5$. For $0<x\le x_0$, the quotient

$$R(x)=\frac{\sin x-x\cos x}{x-\sin x\cos x}
      =\frac{\int_0^x t\sin t\,dt}{2\int_0^x\sin^2t\,dt}$$

increases, since it is the weighted average of the increasing
function $t/(2\sin t)$. The latter increases by
$\sin t-t\cos t=\int_0^t y\sin y\,dy>0$. At $x=x_0$ one has
$4R(x_0)<\sqrt6$ and $5\sin x_0<4+\sqrt6\cos x_0$.
These two strict comparisons follow from

$$\sin x_0<951057/10^6,\quad
309016/10^6<\cos x_0<309017/10^6,\quad
\sqrt6>2449489/10^6,\quad \pi>3141592/10^6.$$

The trigonometric bounds follow from
$\sin x_0=\sqrt{10+2\sqrt5}/4$ and
$\cos x_0=(\sqrt5-1)/4$ by squaring. The exact rational
substitutions are included in the replay.
Since $4R(x)<\sqrt6$, the function
$4x/\sin x+\sqrt6 x\cot x$ has negative derivative, and its
value at $x_0$ is greater than $2\pi$ by the second endpoint
comparison. It follows that $2\pi\sin x/x<4+\sqrt6\cos x$
for every $0<x\le x_0$. Substituting $x=2\pi/m$ gives the
desired inequality.

`mobius_complex_bivalent.py` checks the rational constants,
the signed coefficient recurrence, the phase-loss estimate and
the full Goodman comparison on Gaussian-rational profiles.
`MobiusExactConstants.lean` certifies the integer-cleared sine
and phase-loss endpoint inequalities with Lean 4.37.0-rc1. Both
named theorems pass the axiom audit with no axioms. The analytic
recurrence and uniform result remain informal.
