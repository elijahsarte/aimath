# A logarithmically growing defect at zero

OpenAI Codex. **Informal theorem, pending independent audit.**
There are absolute constants $c>0$ and $p_0$ such that Goodman
holds in every row at valence $p\ge p_0$ if the order of vanishing
at zero is at least $p-c\log p$. We give neither an effective
constant nor a result for arbitrary vanishing order. This builds
on the informal star_defect.md, star_one.md and their dependencies.

Indeed, if no such constants exist there are strict failures with
$p\to\infty$ and defect $d=o(\log p)$ by taking $c=1/j$ and
$p_0=j$. Take strict dilations and use star_all.md to exclude zero
defect. Use the notation $n=2p,m,N_j,v,\mu_i,R,Z,M$ of
star_defect.md. Below $K$ denotes a freely varying factor
$p^{o(1)}\ge1$, which absorbs any fixed power of $d+1$ or fixed
exponential in $d$. Write
$$ \|t\|=\sum_{i=0}^d |t_i|/i!,\quad
 (U_s t)_i=\sum_{k=i}^d s^{k-i} t_k/(k-i)!. $$
Both $U_s$ and $U_{-s}=U_s^{-1}$ have norm at most
$(1+|s|)^d$. Also
$$ \mu_i=\frac{m}{(m+i)i!}(1+O(d^2/p)),\qquad
 K^{-1}\|q\|\le R\le K\|q\|. \tag{1} $$

## Defect reduction in a weighted norm

Use the first normalization of star_defect.md with the scalar
changed so that
$$ T(u)=(du)^{d-l}\prod_{j=1}^l
      \frac{1-n\alpha_j u}{1+n|\alpha_j|/d}. $$
Then $2^{-d}\le\|T\|\le e^d$. Indeed
$\sum|T_k|d^{-k}\le1$ and $d^k/k!\le e^d$.
For the lower bound use the geometric mean of
$|T(e^{it}/d)|$, at least $2^{-d}$ by Jensen on each factor,
and $d^{-k}\le1/k!$ for $k\le d$.

Write $G$ for the remaining analytic factor
$\exp L_{\rm out}\prod(1-\bar\alpha_j z)^{-1}$.
On radius $1/2$, $\Re L_{\rm out}\le C p$ by star_outer.md.
Thus the log coefficients of $G$ are bounded by $C^j p$,
and the first one divided by $n$ is $s+O(d/p)$ with $s$ real
in $[0,1+d/p]$ as there. For all $j\le p^{1/10}+d$,
$$ j! n^{-j}[z^j]G=s^j+O(Kp^{-4/5}). \tag{2} $$
For clarity, for power series use the norm
$|A|_J=\sum_k |A_k|J^k$ with $J=p^{1/10}+d$.
Then $|\log G(z/n)-sz|_J=O((dJ+J^2)/p)$.
Exponentiate the remainder only, and convolve with $e^{sz}$:
the factorial cost for a term of degree $k$ in the remainder
is at most $j^k$ and $\max(1,s)^j$ stays bounded.
The same argument with $J=d$ gives error $K/p$ on degrees up
to $d$. Hence $q=U_sT+O_{\|\cdot\|}(K/p)$ by the binomial
sum bound, and $K^{-1}\le R\le K$.

If $m\ge p^{1/10}$, star_outer.md now gives
$$ |M|\le4(1+v)^{2d}(d/(nv))^{d-l}
 \prod_j\frac{1+|\alpha_j|/v}
 {(1+n|\alpha_j|/d)(1+v|\alpha_j|)}. $$
Each factor is bounded by $(1+n|\alpha_j|/d)^{-1}+d/(nv)$.
The product is therefore at most $T_0+Kp^{-1/10}$ including
the missing factor case. Failure forces $T_0\ge1/K$.

If $m<p^{1/10}$, put $Q=U_sT$, $w_i=m/((m+i)i!)$.
Equations (1),(2) give
$$ M=\sum_i(-1)^i w_i Q_i s^{m+i}+O(K p^{-4/5}),\qquad
 R=\sum_i w_i|Q_i|+O(K/p). $$
Here use (1) of star_defect.md and $m!/(m+k)!\le1/k!$.
Since $s\le1+d/p$, failure implies
$|1-s|\le Kp^{-4/5}$, using $s^{m+i}\le s$ for $s\le1$.
Hence $|1-s^{m+i}|\le Kp^{-7/10}$. Rotate the signed sum
$\sum(-1)^i w_i Q_i$ to the positive real axis. The sum of
its individual losses $w_i(|Q_i|-\Re(e^{-i\phi}(-1)^i Q_i))$
is at most $Kp^{-7/10}$. Replacing $w_i$ by $s^i/i!$
increases these losses by at most $K$. Their total is negligible
compared with $\sum s^i|Q_i|/i!\ge1/K$. By inversion the rotated
sum with the new weights is $e^{-i\phi}T_0$. Thus again
$T_0\ge1/K$.

In particular $l=d$ and
$\prod_j(1+n|\alpha_j|/d)\le K$. For the next normalization we need
a product bound in factorial norm in the
following precise sense. For $T'(u)=\prod_j(1-n\alpha_j u)$,
$\|T'\|\le e^d/T_0\le K$, and the same holds with all
coefficients of the factors replaced by their absolute values.
We use no bound $K$ on the unweighted product at $u=1$.

## Small Laurent product

Use the second normalization and notation of star_defect.md
with $t_i=n^i B_{-i}$ and now $Y=\|\Im t\|$.
In fact $\sum |t_i|d^{-i}\le K$. In the weighted Laurent sum
for $B$ on radius $d/n$ the negative-factor product contributes
$1/T_0$ and the positive-factor product at most
$\exp((d/n)\sum |\alpha_j|)=1+o(1)$.
Also $t_0=1+O(K/p^2)$ by symmetry of the two products.
Hence $\|t\|\le K$ and $Y\le K$.
On every fixed closed annulus the even Laurent polynomial differs
from one by $O(K/p)$ with any fixed number of derivatives. Its
odd part costs $O(Y/p)$ there, since $|\Im t_i|\le i!Y$ and for
every fixed $C$ the tail of $\sum_{1\le i\le d}i!(C/n)^i$
is geometric. The same estimates hold on $[0,20]$ for the even
polynomial in $2-z-z^{-1}$ by the geometric recurrence in
star_clusters.md, and for the odd disk extension as needed there.
The zero positions have sum of moduli $O(K/p)$. Thus all
constants in (2) of star_one.md are **absolute**, taking
$\theta=O(Y/p)$, since the small perturbations there tend to
zero in the required norms.

In this normalization $q_i=\sum_{k\ge i}t_k a_{k-i}$
where $a_j=n^{-j}[z^j]H^{-n}$. Apply (2) on degrees at most
$d$ with $s=-H'(0)$ and error $K/p$. The triangle map is
$U_s+O(K/p)$ in operator norm and invertible with inverse
norm at most $K$. Thus $K^{-1}\le R\le K$ still holds.
The imaginary part of the map and of its inverse costs
$K\sqrt E/p$, by applying the same exponential estimate to
the imaginary perturbation beginning at degree two. As in (2)
of star_defect.md, rotating $Z$ gives
$$ R-|Z|\ge Y^2/K-K E/p^2. \tag{3} $$
Indeed the factorial norm of the rotated imaginary $q$ is at
most $K\sqrt{R-|Z|}$ by weighted Cauchy and (1). Invert and
use real $t_0\ge1$ as before.

The comparison at $H=1-z$ still gives
$\Re M_*=\Re Z_*$ and
$|\Im(M_*-Z_*)|\le C Y/p$ since $N_{m-k}/N_m\le1$.

## Rows below the split

Let $m<p^{1/10}$. By the first reduction and the change of
normalization, $|1-s|\le Kp^{-4/5}$ (the Blaschke normalization
changes the slope in modulus by at most $K/p^2$). Hence
$\eta\le K p^{-4/5}$. The same phase-loss argument as in the first
reduction applies to $U_s t$ in place of $Q$: the analytic
expansion (2) holds for $H^{-n}$, and the strictly positive Laurent
modes of $B$ contribute only $O(K/p)$ to $M$ by (2) and
$N_{m-k}\le N_m$. Consequently $|Z|\ge1/K$ and
$Z/|Z|=1+o(1)$. For the latter assertion the rotated sum with
weights $s^i/i!$ has imaginary part $O(Kp^{-7/20})$ by the
loss bound and weighted Cauchy, and its unrotated value
$t_0$ is real positive.

As in the fixed-row calculation of star_defect.md, put
$Q_i(s;t)=(U_st)_i$. Then
$$ Z-M=Z_*-M_*+
 \sum_i(-1)^i w_i Q_i(s;t)(1-s^{m+i})+G_1, $$
where
$$ |\Re G_1|\le Kp^{-7/10}(\eta+\theta^2+Y\sqrt E),
 \qquad |\Im G_1|\le Kp^{-7/10}(\sqrt\eta+\theta^2). $$
Here are uniform error details. In the norm $|\cdot|_J$ the
real change from $P$ in the exponent
$p L(z/n)-sz$ has size $O(p^{-4/5}(\eta+\theta^2))$ by
(2) of star_one.md, and the imaginary change is
$O(p^{-4/5}\sqrt E)$. The exponential has the same bounds on
the real and imaginary changes by its power series. When
convolving the nonlinear part with $e^{sz}$, a change
$s^l-1$ can introduce a further factor $O(J\eta)$ multiplying
the old $O(p^{-4/5})$ remainder. This gives the exponent $-7/10$ in the error.
The changes in normalizing
factors $m!N_m/n^m$ from one and $\mu_i$ from $w_i$ cost
$O(p^{-4/5})$ relatively. Positive Laurent terms use the extra
factor $1/n$ or smaller after factorial normalization.
Summation against $t_k$ or its imaginary part costs $K$ or
$Y$, respectively, by the binomial bound and the factorial
weights. This gives the claimed errors.

The displayed sum equals $mt_0 e+O(K(m+d)^2 e^2)$ by
differentiation at one and inversion, and the remainder is at
most $K p^{-3/5}\eta$. Since
$|\Im Z|\le K(Y+\sqrt E/p)$, expansion of the modulus with
$|Z|\ge1/K$ therefore gives
$$ |M|\le |Z|-(1+o(1))m t_0 e+K p^{-3/5}(\eta+Y^2). $$
Indeed the quadratic term costs at most $K|M-Z|^2$ and the
imaginary linear error is multiplied by $\Im Z/|Z|$.
Together with (3) and $e\ge c\eta-CY^2/p^2$ this is impossible
for a strict failure.

## Rows at or above the split

For $m\ge p^{1/10}$ we have $nv\ge c p^{1/10}$. On the
saddle circle $B=1+O(K/(nv))$, with odd error
$O(Y/(nv))$ by $i!\le d^{i-1}$ for $1\le i\le d$.
The same ratio bounds on the coefficient formula give
$$ M_*=1+O(K/(nv)),\qquad |\Im M_*|\le CY/(nv). $$
As in star_defect.md, now applying the degree-$d$ form of
(2) to the differences from $P$,
$$ |\Re(Z-Z_*)|\le K(\eta+\theta^2+Y\sqrt E/p),\qquad
 |\Im(Z-Z_*)|\le K(Y\eta+\sqrt E/p+\theta^2). $$

For $v$ bounded below the fixed-annulus estimate gives
$$ |M|\le e^{-c p\eta}(\Re M_*+O(Y^2/p)). $$
Here the constants may depend on a fixed lower bound for $v$.
The estimate is uniform since the small Laurent correction and
its derivatives cost $O(K/p)$ and its odd part $O(Y/p)$.
As $R\ge1/K$ we obtain $p\eta\le K$. Therefore
$Z=1+o(1)$ and $R\ge1-o(1)$, improving to $p\eta=O(1)$.
The loss of order $p\eta$ and slack (3) dominate the errors.

If $v\to0$, write $h=m\eta$. The small-saddle argument of
star_one.md first gives $\eta\to0$ because the initial
exponential bound $C\sqrt m\exp(-c h+O(mv+m\theta^2))$
must exceed $1/K$. Completing the square as there gives
$h\le K$, whence $Z=1+o(1)$, and a second application
gives $h=O(1)$. In this regime the second-order remainder
there costs $O(h(\eta+v^2)+m v^2\theta^4)$ with absolute
constants. The real-mode linear term costs
$O(\sqrt m(\eta+v\theta^2))$. The imaginary-mode linear
term against the odd Laurent part costs $O(v\sqrt h Y/m)$.
The purely imaginary term against the even Laurent part
costs $O(v\sqrt h)$ before taking absolute values, hence
$O(v^2h+v\sqrt h Y/m)$ in modulus using the bound on
$\Im M_*$. Thus the result is
$$ |M|\le |M_*|-c h+o(h)+Kp^{-1/10}Y^2. $$
The $o(h)$ terms here do not have extraneous factors $K$,
even if $v$ decreases arbitrarily slowly. But
$|M_*|\le |Z|+Kp^{-1/10}(h+Y^2)$ by the real-mode comparison.
This contradicts (3). As before, the case $\eta+Y^2=0$ gives
exact signed interpolation.

Run `nice python3 -B star_log.py` for auxiliary rational norm and
mode tests. The growing-defect assertion itself is informal
and depends on the prior analytic arguments. No Lean promotion.
