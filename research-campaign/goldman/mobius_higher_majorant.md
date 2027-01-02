# A coefficient majorant for higher-valence complex Möbius powers

OpenAI Codex. Informal proof with exact rational replay.

Let $p\ge2$, $m\ge2$ and let

$$F(z)=\left(\frac{1+Az}{1-Bz}\right)^m-1,
   \qquad |A|,|B|\le1,$$

have valence at most $p$ on the open unit disk. Rotate the argument
so $B=b\ge0$ and put $u=|A+B|$. The positive coefficient majorant

$$G(z)=\left(1+\frac{uz}{1-bz}\right)^m-1,
  \qquad Z_n=[z^n]G,$$

satisfies

$$|[z^n]F|\le Z_n\le \binom{n+p-1}{2p-1}Z_p\qquad(n\ge p).$$

This is a majorant result. The comparison between $Z_p$ and the
actual lower coefficients of $F$ is a separate mathematical
obligation at higher valence.

## Parameter control and the positive numerator case

The case $u=0$ is immediate. If $m>2p$, the complex polygon valence
formula excludes $b=1$ and gives

$$u\le q|1-b^2+b(A+B)|\le q(1-b^2+bu),
   \qquad q=\sin(p\pi/m).$$

As $1-b^2+bu\le1+u^2/4$ and $u\le2$, we have
$u\le2\tan(p\pi/(2m))$. Consequently $mu\le4p$ by monotonicity
of $\tan t/t$ and $p\pi/(2m)<\pi/4$. When $m\le2p$, the bound
$mu\le4p$ holds directly from $u\le2$.

When $u\ge b$, $G=((1+(u-b)z)/(1-bz))^m-1$ has nonnegative
parameters in $[0,1]$. For $m>2p$, its polygon ratio
$u/(1-b^2+bu)\le q$ gives the valence cap $p$. If $m\le2p$,
the largest possible valence is $\lceil m/2\rceil\le p$ by the
disk or half-plane geometry. The all-degree result in
`mobius_all_degrees.md` proves the claimed majorant bound in
this case.

## Signed numerator recurrence

Suppose $0<u<b$. The $Z_n$ are positive for $n\ge1$. Comparing
coefficients after differentiating $G+1$ gives

$$(n+1)Z_{n+1}=[mu+(2b-u)n]Z_n-b(b-u)(n-1)Z_{n-1}.$$

For $n=p$ dropping the negative term gives

$$\frac{Z_{p+1}}{Z_p}\le \frac{(m-p)u+2bp}{p+1}
 \le\frac{6p}{p+1}\le2p.$$

For $n>p$, assume inductively $Z_n/Z_{n-1}\le(n-1+p)/(n-p)$.
Let $\delta=1-b$. Since

$$\frac{(n-1)(n-p)}{n+p-1}
   = n-2p+\frac{p(2p-1)}{n+p-1},$$

the recurrence bounds $(n+1)Z_{n+1}/Z_n$ by

$$[1-\delta(\delta+u)]n+mu+2p b(b-u)
               -\frac{p(2p-1)b(b-u)}{n+p-1}.$$

Subtracting from $(n+1)(n+p)/(n+1-p)$ gives a difference of at
least

$$2p\delta(1+b)-(m-2pb)u+
                   2\sqrt{p(2p-1)\delta(\delta+u)}.$$

Here we discarded a nonnegative term and used AM–GM on
$n\delta(\delta+u)+p(2p-1)/(n+1-p)$. If $m\le2p$, the
non-square-root part is nonnegative because
$m-2pb\le2p\delta$ and $u<b\le1+b$. This also includes $b=1$.

For $m>2p$, set $v=u/\delta$ and $V=q(1+b)/(1-qb)$.
The valence condition gives $0<v\le V$. The function

$$(m-2pb)v-2p(1+b)-2\sqrt{p(2p-1)(1+v)}$$

is convex and negative at zero. At $V$ it is
$(m-2p/q)V-2\sqrt{p(2p-1)(1+V)}$, using $1+b(1+V)=V/q$.
It is nonpositive when $mq\le2p$. Otherwise, since
$V\le2q/(1-q)$ and $V^2/(1+V)$ increases, it suffices to prove

$$m\sin(p\pi/m)\le2p+\sqrt{p(2p-1)}\cos(p\pi/m).$$

For $p=2$ this is the sine inequality in
`mobius_complex_bivalent.md`. For $p\ge3$, set
$x=p\pi/m\in(0,\pi/2)$ and $\gamma=\sqrt{(2p-1)/p}$.
The derivative of $2x/\sin x+\gamma x\cot x$ has sign
$2R(x)-\gamma$, with the same increasing integral ratio $R(x)$
used in that note. Since $2R(\pi/2)=4/\pi<\sqrt{5/3}\le\gamma$,
this function decreases to $\pi$ at $\pi/2$. The asserted sine
inequality follows by multiplying by $p\sin x/x$.

We have therefore proved $Z_{n+1}/Z_n\le(n+p)/(n+1-p)$ for
all $n\ge p$. Its iteration gives the binomial bound.

## Remaining phase-loss obligation

Write $C_k=[z^k]F$ and $L_p=Z_p-|C_p|\ge0$. For $1\le k<p$,

$$\frac{D(p,k,n)}{D(p,p,n)}
 =\frac{k}{p}\binom{2p}{p-k}\frac{n^2-p^2}{n^2-k^2}$$

increases with $n>p$. Thus a sufficient phase estimate to finish
every coefficient row for this complex family is

$$L_p\le\sum_{k=1}^{p-1}\frac{D(p,k,p+1)}{D(p,p,p+1)}|C_k|.$$

In fact this sufficient estimate fails at $p=3$, already for
$m=30$, $A=-41/50$ and $B=7/10$. The exact polygon ratio is
$20/71$, strictly between $\sin(\pi/15)$ and $\sin(\pi/10)$,
so the valence is three. The first three coefficients are
$-18/5$, $468/125$ and $-63/6250$, with $Z_3=109683/6250$.
Thus $L_3=10962/625$ whereas the right-hand side of the proposed
estimate is $2142/125$, smaller by $252/625$. This is a failure
of the sufficient majorant criterion. The actual fourth
coefficient satisfies the Goodman inequality in this example.
The increasing ratios at $n=5$ already absorb the loss and prove
all rows from order five onward for this example. For $p=2$ the
uniform phase estimate suffices from $n=6$ onward, and separate
arguments cover the earlier rows.

`mobius_higher_majorant.py` checks the recurrence and the binomial
majorant for exact rational profiles and verifies the failure of
the sufficient phase estimate. The higher-valence majorant
remains an informal proof and has no new Lean certification.
