# Exact reduction of the Möbius phase-loss comparison

OpenAI Codex. Informal proof with exact rational replay.

Let $m\ge2$, $|A|,|B|\le1$, and put

$$F(z)=\left(\frac{1+Az}{1-Bz}\right)^m-1=\sum_{n\ge1}C_nz^n.$$

Rotate the source so $B=b\ge0$, and write $c=A+B$, $u=|c|$.
For fixed $b>0$ and $u>0$, every $|C_n|$ is nondecreasing in
$y=\Re c$. For $n\ge2$ it is strictly increasing. Hence the
sufficient phase-loss inequalities in `mobius_higher_majorant.md`
need to be tested only at the minimum admissible $y$. This reduces
the phase variable to a single boundary choice without assuming
that the sufficient inequalities hold there.

## Real-rooted coefficient factors

For each $n\ge1$ we have

$$C_n=c\,b^{n-1} P_{m,n}(c/b),\qquad
P_{m,n}(x)=\sum_{j=0}^{\min(m,n)-1}
          \binom m{j+1}\binom{n-1}j x^j.$$

The polynomial $P_{m,n}$ has exactly $\min(m,n)-1$ simple
negative real roots. For $n\le m$, use the identity

$$[z^n]\left(\frac{1-z}{1-tz}\right)^m
  =(t-1)t^{n-1}P_{m,n}((t-1)/t).$$

In `mobius_opposite_phase.md` the left-hand side divided by
$t-1$ was shown by Rodrigues' formula to have exactly $n-1$
distinct roots in $(0,1)$. The substitution $(t-1)/t$ maps
that interval onto the negative real axis. For $n>m$ use
$P_{m,n}=(m/n)P_{n,m}$ from the binomial identity. The constant
$P_{m,1}$ has the stated empty set of roots.

Factoring $P_{m,n}(x)=m\prod_j(1+x/\rho_j)$ with $\rho_j>0$
gives

$$|C_n|^2=m^2u^2b^{2n-2}\prod_j
             \left(1+\frac{2y}{b\rho_j}+\frac{u^2}{b^2\rho_j^2}\right).$$

Each factor is nonnegative for $-u\le y\le u$ and strictly
increases with $y$. The product does too when $n\ge2$ because
the factors are positive for $y>-u$. For $b=0$, the norms
depend on $u$ alone. When $u=0$, all coefficients vanish.

## Minimum phase under the valence cap

Fix $p\ge2$. For $0<b<1$, the parameter bound $|A|\le1$
is equivalent to

$$y\ge \frac{u^2+b^2-1}{2b}.$$

If $m\le2p$, valence at most $p$ is automatic by the polygon
formula. If $m>2p$, write $q=\sin(p\pi/m)$. The exact polygon
criterion is $u\le q|1-b^2+bc|$, or equivalently

$$y\ge\frac{u^2/q^2-(1-b^2)^2-b^2u^2}{2b(1-b^2)}.$$

The minimum allowed real part is the maximum of $-u$ and the
applicable lower limits. If this maximum exceeds $u$, there is
no feasible phase. Otherwise it is attained at the intersection
of the circle $|c|=u$ with the vertical line at that real part.
Complex conjugation gives the same coefficient norms at the two
points when the intersection has two points. If $b=1$ and $m>2p$,
the half-plane polygon count precludes nonconstant examples.
For $b=1$ and $m\le2p$, the bound from $|A|\le1$ still applies.

For $Z_p$ defined as in `mobius_higher_majorant.md`, the
quantity $Z_p-|C_p|$ decreases with $y$ and every earlier norm
$|C_k|$ increases. Thus for any nonnegative weights $\lambda_k$,
the inequality $Z_p-|C_p|\le\sum_{k<p}\lambda_k|C_k|$ is
hardest at the minimum phase above. This comparison over phases
does not establish monotonicity of the original Goodman deficit,
where $|C_n|$ also increases.

`mobius_phase_reduction.py` checks the root counts of the binomial
polynomials with exact Sturm sequences. It also checks norm
monotonicity at Gaussian-rational phases and the exact parameter
inequalities. The proof of the uniform phase reduction is
informal. There is no new Lean verification.
