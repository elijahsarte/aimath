# One excess degree with arbitrary complex data

OpenAI Codex. Informal proof. This builds on the normalized
concentration in [centroid_excess.md](centroid_excess.md) and
the second-order perturbation analysis of
[centroid_one.md](centroid_one.md).

**Theorem.** For all sufficiently large $p$, every analytic at most
$p$-valent primitive
$$ F'=A(z)/(1-z)^{2p+1},\qquad \deg A\le p+1 $$
satisfies every Goodman row. The numerator can have arbitrary complex
coefficients and unrestricted roots. There is no explicit threshold.
The argument does not address unrestricted analytic functions.

## Recentering and the next scale

Continue a hypothetical sequence of violations from centroid_one.md
with $d=1$. Retain its notation $a_j,G_k,V_p,F_*,t_p=n/p$.
Write $\nu_k=|W_k|$ with $\sum\nu_k=1$. This time rotate the
function to make $S=\sum W_k$ positive real. Put
$$ W_k=\nu_k e^{i\phi_k},\quad
 \eta_k=\nu_k-\Re W_k,\quad \eta=\sum\eta_k=1-S. $$
Let $V_R,V_I$ denote the real and imaginary coefficient parts of
$V_p$. Set
$$ a=[z]V_I,\quad b=V_I(0)-a,\quad m=\sum\nu_k a_1,\quad
 W(z)=V_R(z)+a^2 z(1+z)/2+abz. $$
The letter $W$ without an index denotes a polynomial correction.
The last conclusions of centroid_one.md give
$$ a\ne0,\quad a\to0,\quad b=o(|a|),\quad
 \eta=o(a^2),\quad
 \sum\nu_k a_2\delta_{k/p}/a^2\to\tfrac12\delta_1,\quad
 W=o(a^2). \tag{1} $$
The last estimate holds coefficientwise and locally on the closed
strip with a small complex neighborhood as in that note. Indeed in
its normalization the phase rotation is $1-i\alpha\sigma+o(\sigma)$,
and $a/\sigma$ tends to the nonzero tangent constant there. Thus the
real correction after division by $\sigma^2$ becomes
$V+\alpha P=-z(1+z)P(0)^2/2$. Also the old
$\sum\eta_k/\sigma^2\to\alpha^2/2$ cancels upon replacing the
real part of the old sum by its modulus.

We have $m\to0$, $a^2=o(m)$ and
$\sum\nu_k a_1^2=O(a^2+m/p)=o(m)$. For the middle assertion use
$a_2/a_1=(p-k-1)/(p+k+2)$ for $k<p$ and concentration of the
$a_2$-weighted measures at one. The last assertion follows from
$a_1^2\le2a_2+a_1/p$. Define the positive scale
$$ L=\max\{a^2m,a^2/p,b^2,\eta,\sum\nu_k a_3,
                 \max_{0\le j\le2}|[z^j]W|\}. $$
Then $a^4=o(L)$ and $L=o(a^2)$ by (1), using also $a_3/a_2\to0$
near $k/p=1$. Pass to limits
$$ a^2m/L\to M,\quad a^2/(pL)\to N,\quad b^2/L\to H,\quad
 \sum\eta_k\delta_{k/p}/L\to\lambda,\qquad
 \sum\nu_k a_3\delta_{k/p}/L\to\gamma. $$
As before, with $\theta_x=(1-x)/(1+x)$,
$$ W(z)/L\to W_0(z)=D(z)-z^2(1-z)\int\frac{d\beta(x)}{1+\theta_x z},
 \quad \beta=\gamma-\theta_x^3\lambda,\quad\deg D\le2. $$
Indeed the high coefficients beyond the degree-two truncation of
the matched columns now start at $a_3$. This convergence, interpreted
as in centroid_one.md, holds with derivatives on compact strip sets,
and $\mathcal R_p W/L\to W_0(T)$ for
$T=\lim T_p$, $T_p=(t_p-1)/(t_p+1)$. Also
$$ V_I(z)=a(1+z)+b+O(a^2\sqrt\eta)+O(|a|\sqrt\eta). $$
Only the last, weaker error bound is needed. It holds both on these
strip sets and after applying $\mathcal R_p$, since the remainder
starts with $a_2$ and $\sum a_2|\Im W_k|\le
\sqrt{2\eta\sum\nu_k a_2^2}=O(|a|\sqrt\eta)$.
Multiplying this error by $|a|$ gives $o(L)$.

## Projected output cost

Write
$$ A_0=\mathcal R_p V_R,\quad C_0=\mathcal R_p V_I,\qquad
 B_k=2t_p(t_p+1)/(t_p^2-(k/p)^2),\quad I=\sum\nu_k/B_k. $$
By the exact reciprocal-column identity, for some phase $\psi$
a violation requires
$$ A_0\cos\psi+C_0\sin\psi>
 \tfrac12\sum B_k\nu_k\big((\sin\phi_k-\sin\psi)^2+
                         (\cos\phi_k-\cos\psi)^2\big). $$
Since $A_0=O(a^2)$, $C_0=O(|a|)$, $B_k\ge2$ and
$\sum W_k=1-\eta$, this forces $\psi=O(|a|)$ modulo $2\pi$.
Complete the square using $\sum\nu_k\sin\phi_k=0$. With
$l=\sin\psi$ we obtain
$$ A_0+C_0^2 I/2+o(L)\ge
 \frac{(l-C_0 I)^2}{2I}+
 \tfrac12\sum B_k\nu_k\left(
   (\sin\phi_k-l+l/(IB_k))^2+(\cos\phi_k-\cos\psi)^2\right). \tag{2} $$

The inverse weights satisfy uniformly
$$ I=\frac{T_p}{1+T_p}+m\frac{(1-T_p)^2}{1+T_p}+o(m),\quad
 I\gtrsim m,\quad \operatorname{Var}_{\nu}(1/B_k)=o(m). $$
Indeed $1-(k/p)^2=4a_1+O(a_1^2+a_1/p)$, and
$1/B_k=T_p/(1+T_p)+(1-(k/p)^2)/(2t_p(t_p+1))$.
Using the consecutive ratios
$$ r_1=T_p-(1-T_p)^2/(2p)+O(p^{-2}),\quad
 r_2=T_p^2-3T_p(1-T_p)^2/(2p)+O(p^{-2}), $$
direct expansion gives
$$ \frac{A_0+C_0^2 I/2}L\to
 W_0(T)+\frac{HT}{2(1+T)}
 +\frac{M}2(1+T)(1-T)^2
 +\frac{N}4(1+T)(1-T)^2. \tag{3} $$
Indeed $A_0=\mathcal R_p W-a^2(r_1+r_2)/2-ab r_1$ and
$C_0=a(1+r_1)+b+O(|a|\sqrt\eta)$.

In particular $l=C_0 I+O(\sqrt{LI})$. Hence the squared norm of
$l-l/(IB_k)$ in $L^2(\nu)$ is
$O(a^2+L/I)o(m)=o(L)$. The constant difference $1-\cos\psi$
also has squared norm $o(L)$. Dropping the first square in (2)
and bounding all $B_k$ below by $2(1+1/t_p)$, the right side
divided by $L$ has liminf at least $2(1+1/t)\lambda([0,1])$,
since the unweighted sum of squared phase discrepancies from 1
is $2\eta$. This gives a lower bound for (3) even when $t=1$.

## The radial shift in the endpoint equations

Use the strip setup in centroid_one.md at any fixed radius
$R=(1+y^2)/4$, $y>0$, and divide both $E_p,Y_p$ there by two to
get $E,Y$ tending to one. Put $z=z_s$, $q=z/(1+z)$,
$\partial=d/d\xi=(z/s)d/dz$. The normalized derivative generating
$Y-E$ is $qV_p$. Passing from derivatives to the strip primitives
integrates against $p e^{-p v}$ at $\xi-v$ as before. In particular
a uniformly analytic bounded function $g$ is carried to
$g-\partial g/p+O(p^{-2})$ there, with the error multiplied by the
bound for $g$. This follows by Taylor expansion and the exponentially
small initial segment. It holds also for derivatives on smaller
compact sets. Real and imaginary coefficient parts commute with
this operator.

For the symmetric comparison, with coefficient parts as in the
previous note,
$$ E_R=1-m/u+o(m)+O(e^{-cp}),\qquad
 E_I=O(\sqrt{\eta}\sqrt{a^2+m/p}) $$
for some $c>0$ depending on the strip. To check the first-order
term, the normalized reciprocal derivative column is
$$ q\left((1-z)\sum_{j\ge0}(-1)^ja_j z^{-j-1}+G_k(z)\right)
   =1-a_1/u+O(a_2). $$
The remainder bound follows by the shifted binomial estimate for
both $z$ and $1/z$. Taking the weighted sum proves the real estimate
by (1), and the imaginary one follows by subtracting the constant
column, using $\sum\Im W_k=0$ and Cauchy–Schwarz. In particular
$|a| E_I=o(L)$ since $a^2(a^2+m/p)=o(L)$.

Let $J=\log Y-\log E$ on the branch near one. Then
$$ J_R/L\to q W_0(z)+H q^2/2+M z^2/(2u),\qquad
 J_I=a z+o(|a|). \tag{4} $$
Here is the cancellation at finite $p$. Write
$X=Y-E$. Its real part in coefficients is
$$ X_R=qW-a^2 z^2/2-abzq+(a^2/2p)\partial z^2+o(L). $$
Its imaginary part in coefficients is
$$ X_I=az+bq-(a/p)\partial z+o(L/|a|). $$
These follow from the integral rule, $|b|=o(|a|)$ and $L\ge a^2/p$.
Through error $o(L)$ the real part of $J$ in coefficients is
$X_R(1+m/u)+X_I^2(1+2m/u)/2$, as higher real terms are
$O(a^4)=o(L)$ and $|a|E_I=o(L)$. The two terms with $\partial z$
cancel exactly to the indicated order. This yields (4).

The remaining shift comes from the change of radius of the
two endpoint inverses. Set $M_p=\log Y$, $B=(M_p(i\pi)+M_p(-i\pi))/2$,
and solve the same contraction equations
$$ \xi=\xi_j+(B-M_p(\xi))/p,\qquad
 \xi_j=i(-\pi+2\pi j/p),\quad 0\le j\le p. $$
All interior disks of radius $1/p$ lie in the strip. For the upper
endpoint $s=iy$ set $z=z_{iy}$. At this endpoint the imaginary part
of $M_p(i\pi)-B$ equals $\Im J_R(i\pi)$, by symmetry and
periodicity of $E$. Its real part is $-a\Im z+o(|a|)$. The upper
solution has displacement $\Delta$ satisfying
$$ \Re\Delta=a\Im z/p+o(|a|/p),\qquad
 p\Im\Delta=-\Im J_R(i\pi)-
       (a^2/p)\Im z\,\Re(z/s)+o(L). $$
Indeed $\Delta=O(|a|/p)$, $M_p'=o(1)$ and the imaginary part
of $M_p'$ at the endpoint is $a\Re(z/s)+o(|a|)$ by (4) and the
bound on $E_I$. The term with $\Im\Delta$ in Taylor's formula
is absorbed, first giving $\Im\Delta=O(L/p)$ and then the displayed
expansion. The quadratic Taylor error is $O(a^2/p^2)=o(L)$.
The lower endpoint gives the opposite expression for $p\Im\Delta$
up to $o(L)$, since $\Re(z/s)$ is unchanged by conjugation.

At $s=iy$, $\Im z\,\Re(z/s)=\Im(z-z^2/2)$. If the sum of the
two phase terms inside the minus sign were strictly positive
after division by $L$ in the limit, both endpoint solutions would
lie strictly inside the strip. Exponentiation then contradicts
$p$-valence, exactly as in centroid_one.md. Thus
$$ \Im(q Z(z))\le0,\qquad
 Z(z)=W_0(z)+Hq/2+M(1+z)(1-z)^2/2+N(1+z)(2-z)/2. $$
In this identity $z^2/(2u)=q(1+z)(1-z)^2/2$.

## Closing the inequality

As in centroid_one.md, $K(s)=Z(z_s)/(s+1)$ satisfies nonpositive
boundary real part and
$$ c=\lim_{s\to0}sK(s)=-\beta(\{0\})-H/4
     \le\lambda(\{0\})-H/4. $$
The same semicircle and Hopf argument gives
$Z(T)\le(1+1/t)c$, strictly unless $K=c/s$. But (3) gives
$$ 2(1+1/t)\lambda([0,1])+N(1+T)(3-T^2)/4
       \le Z(T)\le (1+1/t)(\lambda(\{0\})-H/4). $$
Hence $\lambda=0$, $N=H=0$, $c=0$ and $Z=0$. The coefficient of
$z^3$ in this identity is
$$ \int (1+\theta_x)\,d\gamma(x)+M/2=0. $$
Consequently $\gamma=0$, $M=0$, $D=0$. This contradicts the
definition of $L$, since at least one normalized quantity in its
finite maximum has limit one. This proves the assertion.

Run python3 -B centroid_shift.py for 500 phase and margin systems
and 19,434 exact rational row checks. The analytic argument and
the existence of the threshold are informal. No Lean certification.
