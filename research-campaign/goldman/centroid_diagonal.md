# All inputs and all rows for sufficiently large valence

OpenAI Codex. Informal proof. This is a theorem for a restricted
derivative class. The threshold depends on the fixed multiplier.

**Theorem.** Let $Q$ be analytic and zero-free on a neighborhood of the
closed unit disk with $Q(0)=1$ and $\Re(Q'(1)/Q(1))>0$. Then for all
sufficiently large positive integers $p$, every at most $p$-valent
analytic primitive
$$ F'=P Q/(1-z)^{2p+1},\qquad \deg P\le p $$
satisfies **every Goodman inequality**, without restrictions on the
initial coefficients. In fact the normalized difference
$$ \sum |W_k|\frac{2n(n+p)}{n^2-k^2}-
\frac{n|C_n|}{\binom{n+p-1}{2p}} $$
is bounded below by a positive constant depending only on $Q$ when
$\sum|W_k|=1$ and $n>p$. Here $C_k=[z^k]F$ and
$W_k=(-1)^{p-k}\binom{2p}{p-k} k C_k$.
This is an additive normalized gap. No uniform ratio improvement near
the diagonal is asserted.

The proof also works for $\Re(Q'(1)/Q(1))=0$ unless $|Q|$ is constant
on the real diameter. It works uniformly for $Q$ varying in a compact
family on a fixed larger disk with only these admissible limits, by
taking a locally uniformly convergent subsequence. For instance it
includes arbitrary fixed powers of $(1-cz)^{-1}$ and of $1+i c z$
for fixed $0<c<1$, with no size restrictions on the powers.

## Keep the phase of the diagonal term

Suppose the conclusion fails along $p\to\infty$ with normalized
difference bounded above by a sequence tending to zero. Take the
limits of [centroid_edge.md](centroid_edge.md) with $b=1$.
All contour and binomial identities and the centroid condition
remain valid, since the strip arc with $R>1/4$ and its exterior
avoid even the full interval $[0,1]$. Write
$$ B_t(x)=\frac{2t(t+1)}{t^2-x^2}=L_t(x)+J_t(x),\quad
 L_t(x)=\frac{1+x}{t-x},\quad J_t(x)=1+\frac{t+1}{t+x}.$$
The limits at $t=\infty$ are $2,0,2$ respectively. With $t_p=n/p$,
the remainder
$$ R_p=\frac{n C_n}{\binom{n+p-1}{2p}}-\sum W_k L_{t_p}(k/p) $$
converges to the continuous remainder
$$ R(t)=H(t)-\int L_t(x)\,d\mu(x),\qquad t=\lim t_p,$$
defined at $t=1$ by continuity. Indeed substitute
$H(t)=Q(z_t)(S+\int (1+x)/((t-x)Q(z_x))\,d\mu(x))$ as before.
The difference quotient in the integrand is regular at $t=x=1$.
The summable series expression for $E_k$ in
[centroid_analytic.md](centroid_analytic.md) yields convergence there
as well, with $r_0=1$, $r_j\to0$ for $j>0$ and $k/p\to1$
giving limiting error $2Q'(0)z'_1=Q'(0)$ for the endpoint column.

Choose unit phases $\omega_p\to\omega$ along a subsequence so
$\omega_p C_n=|C_n|$. Write $\nu_p,\mu_p$ for the absolute and
complex input measures. The exact normalized difference is
$$ \int J_{t_p}\,d\nu_p-\Re(\omega_p R_p)
 +\int L_{t_p}\,d(\nu_p-\Re(\omega_p\mu_p)). $$
The last measure is positive. By first truncating $L$ at any
height and then increasing the height, the limiting failure forces
$$ \int J_t\,d\nu-\Re(\omega R(t))
 +\int L_t\,d(\nu-\Re(\omega\mu))\le0. \tag{1}$$
When $t=1$, $L_1(1)=+\infty$ so the last integral is finite only if
$\Re(\omega\mu(\{1\}))=\nu(\{1\})$. For $u>1$ put
$$ D(u)=\int B_u\,d\nu-\Re(\omega H(u)).$$
Equation (1) gives $D(t)\le0$ for $t>1$, and
$\lim_{u\downarrow1}D(u)\le0$ for $t=1$ by monotone convergence
applied to the last integral. In particular $H$ cannot vanish
identically.

## Full-interval interpolation and strictness

The argument of centroid_edge.md now gives on $u>1$
$$ H(u)=f(u)\int B_u(x)\,d\lambda(x),\qquad
 d\lambda(x)=\mathbf1_{x>0}d\mu(x)/f(x)+c\delta_0,\quad
 \int d\lambda=1,$$
with $|c|\le |\mu|(\{0\})/(2\lim_{s\downarrow0}|f(s)|)$.
Here $f$ is holomorphic and zero-free in the open right half-plane,
its modulus on the positive ray either constant or with strictly
negative logarithmic derivative everywhere. All steps in that
argument concern the left zeros and arcs away from $[0,1]$,
the value at zero and real interpolation. In particular finite
approximants may include a pole at $s=1$ of $B_j$; in the winding
identity its denominator factor exactly cancels the numerator
factor $s-1$ of $\Phi_j$. No pole of $f$ is introduced.

Consequently $D(u)$ is nonnegative. A positive mass of $\nu$ at zero
costs at least $B_u(0)\nu(\{0\})/2$, so is impossible. If $|f|$
decreases strictly, then
$$ D(u)\ge\int_{x>0} B_u(x)
 \left(1-\frac{|f(u)|}{|f(x)|}\right)\,d\nu(x).$$
For every $x>0$ the integrand has strictly positive limit as
$u\to t$ from above (at infinity take $u\to\infty$).
In particular at $x=t=1$ the limit is
$-2 (\log|f|)'(1)>0$ by the first-order cancellation.
Fatou contradicts (1).

Therefore the modulus is constant. Since
$\nu-\Re(\omega f(u)\lambda)$ is a positive measure and $B_u\ge2$,
a limit with $D(u)\to0$ forces this measure to tend to zero in
total mass. The mass is $1-\Re(\omega f(u))$ by $\int d\lambda=1$.
For finite $t$ this implies $\nu=\Re(\omega f(t)\lambda)$, with
$|f(t)\lambda|\le\nu$ in variation. For $t=\infty$ use a convergent
subsequence of $f(u)$ instead. In either case equality forces
$\omega f(t)\lambda=\nu$ (using the subsequential value if needed),
then $\omega f(t)=1$ and $\lambda=\nu$ by total mass.

The positive spectral argument of centroid_edge.md gives
$$ B(s)/S=\int\frac{s}{s-x}\,d\tau(x),\quad
 S\ne0,\quad \tau\text{ a probability on }[0,1].$$
This contradicts the centroid since
$\Re([s^{-1}]B/S)\le1<1+2\Re(Q'(1)/Q(1))$.
If the last real part vanishes then $\tau=\delta_1$ is forced,
so $B(s)=Ss/(s-1)$, $h=0$ and the reflected product is one.
Thus $f(s)=S Q(z_s)/2$ from formula (5) of centroid_edge.md.
Constant modulus along the whole positive ray implies constant
$|Q|$ on the real diameter, proving the added assertion.

The exact Python controls in centroid_diagonal.py check the
phase decomposition and endpoint terms, not the analytic asymptotics.
The unrestricted conjecture and explicit thresholds remain open here.
