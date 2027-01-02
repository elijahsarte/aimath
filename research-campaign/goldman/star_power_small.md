# Small rows without exponential losses in the defect

OpenAI Codex. Informal continuation of star_power.md under its
hypotheses through (5). We exclude strict failures for
$m\le p^{1/10}$, $d=p^{o(1)}$. This uses the earlier analytic
inputs. Large rows need their own argument.

Let $J=m+d$, $D=\eta+Y^2$, $D'=D+\Delta$, $A_x=A_*+x(A-A_*)$ for $0\le x\le1$.
From the small-row slope estimate and (4), $\eta\le Kp^{-4/5}$.
Write $a_j(x),b'_j(x)$ for the coefficients of $e^{\pm A_x}$.
For a series $f$ put $|f|_J=\sum |f_j|J^j$.
By (2) of star_one.md and Cauchy on a fixed small disk,
$A-A_*=-eu+W$ with
$$ |\Re W|_J\le KJ^2 D/p,\qquad |\Im W|_J\le KJ^2\sqrt E/p. $$
Consequently both coefficient families are bounded by $2/j!$
through $J$, and their imaginary parts by $KJ^2\sqrt E/(p j!)$.
Indeed factor out $e^{\pm(1-xe)u}$ and apply the series norm
to the rest, as in star_power.md. With $J=d$ these estimates
also hold for indices through $d$.

Use (1) there at fixed $q$, so no large change of triangular
coordinates is necessary. The nonlinear direction contributes
to $\sum q_i\,d C_i(A_x)/dx$ at most
$KJ^2D'/p$ in real part and $KJ^2(\sqrt\eta+D)/p$ in imaginary
part. Indeed $i!|\partial_l C_i|\le4lJ^l$ and the same bound
for its imaginary part gains $KJ^2\sqrt E/p$ by the preceding
product estimate. The extra $l$ sums geometrically by Cauchy.
The forward triangular map could lose $2^d$, so use (5)
to control the imaginary part of $q$ directly.
No bound by $Y$ alone is required.

The linear direction equals exactly
$$ -e C a_{m-1}(x)\sum_i q_i b'_i(x). $$
At $x=1$ the sum is $t_0$. Its change along the segment is
$O(K(\eta+\sqrt E/p+Y^2/p^3))$ by the degree-$d$ series
estimate on the difference of inverse exponentials.
Also $Ca_{m-1}(x)=m(1+O(Kp^{-7/10}))$ by the factorial estimate.
Thus the integrated linear term is $-me t_0+O(Kp^{-3/5}D')$.

For precision about positive Laurent modes, define
$u_k(x)=\sum_{i\ge k}q_i b'_{i-k}(x)$ and
$$ P(x)=C\sum_{k=1}^{\min(d,m)}n^{-2k} u_k(x)a_{m-k}(x). $$
The exact comparison is $Z=\sum_i q_i C_i(A_*)+P(0)$ by
signed interpolation. The actual $M$ uses $x=1$ and replaces
$u_k(1)=t_k$ by its conjugate in $P(1)$. This conjugation costs
$K m Y/p^2$ in imaginary part and gains a further
$KJ^2\sqrt E/p$ in real part. For $P(1)-P(0)$ the real cost
is $K m J D'/p^2$ and the imaginary cost is
$K m J (\sqrt\eta+D')/p^2$. To see this, each derivative of
$a_j,b'_j$ along the segment has real cost
$K(J\eta+J^2 D/p)/j!$ and imaginary cost
$KJ^2\sqrt E/(p j!)$. Use $J=d$ for $b'$, pay $d^k$ on
inversion, apply (5), then sum $(md/n^2)^k$ geometrically.
For the real cost here allow an extra factor $J$ from $a_j$.

Finally the small-row alignment before the change of normalization
in star_power.md implies $|Z|\ge1/K$. In the current normalization
$\Re Z>0$ as well. Indeed $t_0=\sum (-1)^i q_i/i!+o(1)$, and
the loss of projection along $Z$ in this last sum is at most
$K\Delta=o(1)$ by the preliminary phase bound, invariant up to
scaling. Thus $\cos\phi=1-o(1)$. Expanding the modulus around
$Z$, the imaginary error is multiplied by $\sin\phi$ from (5),
and the quadratic error is bounded by $K|M-Z|^2$. This gives
$$ |M|\le R-\Delta-me t_0\cos\phi+Kp^{-3/5}D'. $$
By (4),(5), $D'\le K(\eta+\Delta)$ and the possible negative
part of $e$ costs at most $K Y^2/p^2$. This contradicts failure,
including when $D'=0$.
