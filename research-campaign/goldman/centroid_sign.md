# Signed obstruction with two excess degrees

OpenAI Codex. Informal argument. Use the analytic at most $p$-valent
primitive and numerator of [centroid_window.md](centroid_window.md),
now without any support condition. Normalize $\sum|W_k|=1$ and set
$S=\sum W_k$. For $S\ne0$ write $h_j=\Im([z^{p+j}]A/S)$, $j=1,2$.

For every fixed $K\ge0$ all Goodman rows hold for sufficiently large
$p$ provided
$$ h_1 h_2\ge -K h_1^2/p. $$
This includes sign agreement. When $S=0$ the earlier concentration
theorem excludes failures for large $p$. In fact, along any sequence
of failures with $p\to\infty$ we must have
$$ -h_1h_2=(1+o(1))(m_3+h_1^2m_1/2),\qquad
 h_1^4+h_1^2/p+1-|S|=o(-h_1h_2), $$
with $m_j=\sum |W_k|a_j$ the binomial moments. The product is
eventually strictly negative.

## A scale including the mixed term

Follow [centroid_shift.md](centroid_shift.md) and centroid_window.md,
rotating to $S=1-\eta>0$. The initial tangent reduction for $d=2$
did not need a window. Thus, with $m=m_1$, $w=m_2$,
$$ V_I=(1+z)(a+c_2z)+b+R_I,\quad a\to0,\quad a\ne0,\quad
 b,c_2=o(|a|),\quad V_R=-a^2 z(1+z)/2+o(a^2), $$
$$ m=o(1),\quad m_3+\eta=o(a^2). $$
Keep the same corrected polynomial
$$ W=V_R+z(1+z)(a+c_2z)^2/2+bz(a+c_2z)
     +a^2m(1+z)(1-z)^2/2+a^4 z^3(1+z)/8. $$
Use
$$ L=\max\{a^2/p,a^4,b^2,\eta,m_3,a^2m,|ac_2|,
                    \max_{0\le j\le2}|[z^j]W|\}. $$
Then $L=o(a^2)$ and $c_2^2=o(L)$. Also $a^2w=o(L)$. Indeed for
$k/p>1-\epsilon$ we have $a_2\le\epsilon a_1$ and elsewhere
$a_2\le C_\epsilon a_3$ eventually. Let $p$ and then $1/\epsilon$
tend to infinity. Hence $a^2\sum\nu_k a_1^2=o(L)$ by the usual
$a_1^2\le 2a_2+a_1/p$. The remainder $R_I$ starting in degree
three is $O(\sqrt{\eta m_3})=O(L)$ on compact strip sets and
under $\mathcal R_p$ by the shifted column estimate.

Pass to subsequential limits
$$ (a^2/p,a^4,b^2,a^2m,ac_2)/L\to(N,J,H,M,U),\qquad
 \sum\eta_k\delta_{k/p}/L\to\lambda,\quad
 \sum\nu_k a_3\delta_{k/p}/L\to\gamma. $$
With $\theta_x=(1-x)/(1+x)$, $\beta=\gamma-\theta_x^3\lambda$,
the same column convergence gives
$$ W/L\to W_0=D(z)+z^3\int\frac{1+\theta_x}{1+\theta_x z}d\beta(x)
       +(U+M/2)z^3+J z^3(1+z)/8,\qquad \deg D\le2. $$
Here $D$ retains all low coefficients, so the rational tail begins
in degree three. The limit also applies to the output functional
with evaluation at $T=\lim T_p$.

## Uniform output comparison

In the expansion in centroid_window.md use
$$ I=T_p/(1+T_p)+m(1-T_p)^2/(1+T_p)+O(w+m/p). $$
The error multiplied by $a^2$ is $o(L)$, as is
$|a|m(|b|+|c_2|)$. All other estimates for $A_0+C_0^2 I/2$ are
unchanged. To retain the full phase loss even if $I$ tends to zero,
keep both sine squares of (2) in centroid_shift.md together as
$$ \tfrac12\sum\nu_k B_k(\sin\phi_k-l+C_0/B_k)^2. $$
This follows by expanding and using $\sum\nu_k\sin\phi_k=0$.
The mean gives the same $l=C_0 I+O(\sqrt{LI})$ by Cauchy–Schwarz.
After bounding $B_k$ below by $2(1+1/t_p)$, subtract the unweighted
mean inside the square. The centered $C_0/B_k$ has squared norm
$O(a^2(w+m/p))=o(L)$, so the resulting squared norm is at least
$\sum\nu_k\sin^2\phi_k+o(L)$.

For $T>0$ retain the cosine completion and its quartic correction
as in centroid_window.md, using $\operatorname{Var}_\nu(1/B_k)=o(1)$
and $I$ bounded below. At $T=0$ directly use $1-\cos\psi=o(a^2)$.
With the same lower bound for $B_k$ this gives
$$ 2(1+1/t)\lambda([0,1])\le W_0(T)+Hq(T)/2+
         N(1+T)(1-T)^2/4,\qquad q(z)=z/(1+z). $$

## Closing the phase argument

The strip estimates now have
$$ E_R=1-m/u+O(w+\eta+m/p+e^{-cp}),\qquad
 E_I=O(\sqrt{\eta(w+m/p)}). $$
The errors times $a^2$ and $|a|$ respectively are $o(L)$.
Also $a^2m^2=o(L)$. Thus the fourth-order calculation and endpoint
shifts from centroid_window.md apply unchanged with
$$ Z=W_0+Hq/2+N(1+z)(2-z)/2. $$
As in centroid_shift.md the pole coefficient at zero in the
$s$-plane is $-\beta(\{0\})-H/4$. Hence
$$ 2(1+1/t)\lambda([0,1])+N(1+T)(3-T^2)/4
   \le Z(T)\le(1+1/t)(\lambda(\{0\})-H/4). $$
The equality argument gives $\lambda=0$, $N=H=0$, $Z=0$.
Degree five forces $\int\theta_x^2(1+\theta_x)d\gamma=0$, so
$\gamma$ is supported at one. Degree four gives $J=0$, then
$$ U=-M/2-\gamma([0,1]). $$
Since $D=0$, normalization excludes $U=0$. Therefore $U<0$.

Finally $h_1=a+o(|a|)$ and $h_2=c_2+o(L/|a|)$, because the
imaginary column corrections are bounded by
$O(\sqrt{\eta(w+m/p)})$ and $S=1-\eta$. This proves the two
necessary asymptotics on each extracted subsequence and hence on
the original sequence, and proves the sign test.

Run python3 -B centroid_sign.py for exact rational checks of the
square completion and tail coefficients. No Lean verification.
