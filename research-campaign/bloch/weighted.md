# Weighted parity estimate

Use the conditional angular setup of stretch.py. Write the normalized
derivative as $f'(z)=1+\sum_{n\ge2} b_n z^n$, with $|b_2|\le1$ and
$|f'(z)|\le 1/(1-|z|^2)$. For the balanced triple $(w_j,u_j)$ put
$h_n=R(R/\rho)^n\sum_j w_j u_j^n/(n+1)$. The full projection is
$R+\Re\sum_{n\ge2}\rho^nb_nh_n$. Assume its even part including $R$
is $d+z$ with $d=.44860164$ and $z\ge0$. This follows from the
conditional antipodal hypothesis by averaging.

For real $a,b$, use $g(w)=(1+a w^2+b w^4)f'(\rho w)$. Parseval
gives $\sum_{n\ge2}|g_n|^2\le P=(1+a^2+b^2)/(1-\rho^2)^2-1$.
Stop at $N=100$, with $c_n=0$ above $N$ and
$c_n=h_n-a c_{n+2}-b c_{n+4}$ down through $2$.
The nonconstant truncated sum is exactly
$\sum_{n=2}^N g_n c_n-a c_2-b c_4$ by reindexing. The even and odd
omitted parts each have modulus at most
$T=R(R/\rho)^{N+1}/((N+2)(1-R/\rho)(1-\rho^2))$ by Cauchy.

Set $x=\Re g_2$, $\beta=\rho^2-a$, $u=\Re c_2$.
Then $x+\beta\ge0$. Put
$G\le R-d-T-\rho^2 u-b\Re c_4$.
After removing the real coordinate $x$, the negative of the remaining
even linear functional is at least $G-z+(x+\beta)u$.
Let $M$ bound its squared coefficient norm and $S$ the odd squared
norm. For $\lambda=G/M>0$ with $\lambda u\ge\beta$, completing
squares bounds even energy from below by
$$x^2+2\lambda(G-z+(x+\beta)u)-\lambda^2 M
\ge \beta^2+G^2/M-2\lambda z.$$
With $L=P-\beta^2-G^2/M>0$, Cauchy gives projection at least
$d+z-\sqrt{S(L+2\lambda z)}-T$. When $L\ge\lambda^2 S$, this
is minimized at zero. The code returns a sentinel on failed tests.

In fixed point units the power error grows by at most two per step
since multiplication by each atom preserves length. Convex averaging
with three rounded products adds at most six. The recurrence contributes
three additional units per component per stage. As $R(R/\rho)^n/(n+1)<1$,
the uniform per-component allowance is
$\lceil(2N+9)/(1-a-|b|)\rceil$. All inequalities use the adverse
endpoints. The test at $(49/8000,13/20)$ separates the old tangent,
quadratic multiplier and quartic multiplier by rational comparisons.
This is conditional arithmetic and an informal proof, without Lean verification.
