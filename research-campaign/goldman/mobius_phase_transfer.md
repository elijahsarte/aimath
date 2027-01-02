# An all-valence Goodman bound from exact phase transfer

OpenAI Codex. Informal proof with exact rational replay.

Let $p\ge2$ and $m\ge2$. Suppose
$F(z)=((1+Az)/(1-Bz))^m-1=\sum_{k\ge1}C_kz^k$ has valence
at most $p$ on the open unit disk, with $|A|,|B|\le1$. Rotate
the source so $B=b\ge0$ and write $A+B=u\zeta$ for $u>0$ and
$|\zeta|=1$. The constant case is immediate. Set $r=b|1-\zeta|$.
Then the Goodman row at every $n>p$ such that

$$r\le\frac{2(n^2-p^2)}{n^2-(p-1)^2}$$

holds. In particular, every row holds when $r\le1+1/(2p)$,
and all sufficiently high rows hold for every fixed admissible
parameter pair. The result is uniform in $m$.

## Exact composition of the positive majorant

The positive majorant $G(z)=(1+uz/(1-bz))^m-1$ satisfies

$$G=F\circ\phi,\qquad
\phi(z)=\frac{\overline\zeta z}{1-b(1-\overline\zeta)z}.$$

This follows by substituting into
$(A+B)\phi/(1-b\phi)=uz/(1-bz)$. Only a neighborhood of zero
is needed for the coefficient identity. Writing $Z_p=[z^p]G$
and expanding each term of the composition gives

$$Z_p=\sum_{k=1}^{p}\binom{p-1}{k-1}
 \overline\zeta^{\,k}[b(1-\overline\zeta)]^{p-k}C_k.$$

The last summand has modulus $|C_p|$. Hence

$$Z_p-|C_p|\le\sum_{k<p}\binom{p-1}{k-1}r^{p-k}|C_k|.$$

## Compare the phase weights to Goodman weights

For $s=p-k$, write $\beta=n^2-p^2>0$. The ratio of the relative
Goodman weight to the corresponding binomial factor equals

$$\frac{D(p,k,n)}{D(p,p,n)\binom{p-1}{k-1}}
 =\frac{\binom{2p}s}{\binom p s}
   \frac{\beta}{\beta+s(2p-s)}.$$

The first factor is at least $2^s$, by its falling-product
formula. The second is at least $1/(1+s\eta)$ where
$\eta=(2p-1)/\beta$. If $r\le2/(1+\eta)$, Bernoulli's
inequality gives

$$r^s\le\frac{2^s}{(1+\eta)^s}\le\frac{2^s}{1+s\eta}.$$

The bound on $r$ is exact for this termwise comparison because
at $s=1$ the two product bounds are equalities. Together with
$|C_n|\le Z_n\le D(p,p,n)Z_p$, the comparison proves the row.
The threshold increases with $n$ and at $n=p+1$ equals
$1+1/(2p)$. Also $r<2$: equality would require $b=1$ and
$\zeta=-1$, forcing $|A|=1+u>1$. Thus each fixed pair satisfies
the row condition whenever $\beta\ge r(2p-1)/(2-r)$.

`mobius_phase_transfer.py` checks the exact composition identity
on Gaussian-rational profiles and the weight comparison with
rational arithmetic. There is no new Lean verification. The
conclusion covers an explicit part of every valence class and
leaves the remaining early rows outside the stated phase region
as separate obligations.
