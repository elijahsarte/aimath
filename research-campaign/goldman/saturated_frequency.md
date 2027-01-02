# A frequency-dependent second-tail estimate

OpenAI Codex. Informal proof. For $F=z^p+O(z^{p+1})$ analytic
and at most $p$-valent on the disk, $p\ge2$, we have
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},\qquad j\ge1,\quad
 14(j-1)\le2p-1. $$
Equality holds precisely for rotated Koebe powers. This improves
[saturated_pair.md](saturated_pair.md) by a sharper second loss
and by retaining one prefactor in the coefficient recurrence.

## Second loss

Use $H=1-rz+R_0$ with $R_0=\sum_{k\ge2}b_kz^k$.
In the notation of saturated_third.md the improved inequality is
$$ M_2+4|b_2|^2\le(19/2)\delta. $$
As $M_2=I_2+T_2$ and $I_2\le9I_1$, it suffices to prove
$$ T_2+4|b_2|^2\le(19/2)\sum_{k\ge2}(2k-1)|b_k|^2. $$
For degree $j-1$ let $a_j=(j-1)/j^2$. We seek decreasing
$\alpha_j>a_j$, $j\ge2$. Write
$d_j^*=a_j\alpha_j/(\alpha_j-a_j)$, so
$a_j|u+v|^2\le\alpha_j|u|^2+d_j^*|v|^2$.
Above degree one the coefficients of $(H^2)'/2$ equal those of
$H R_0'-rR_0$. The squared norm of multiplication by $H$ for the
$\alpha$ weights is at most $9/2$ as in saturated_five.md.
Subtracting the degree-one output $2b_2$ gives
$$ T_2+4|b_2|^2\le\sum_{k\ge2}
 (18k^2\alpha_k+4d_{k+1}^*)|b_k|^2
 +(4-16\alpha_2)|b_2|^2. $$

For $k\ge41$ take $\alpha_k=1.03/k$ so $d_k^*\le35/k$.
Then $.46k\ge9.5+140/(k+1)$ as required. At $k=40$ use
$35/41$ for $d_{41}^*$ as an upper bound. Working downwards
choose each $\alpha_k$ making the displayed charge equal to
$9.5(2k-1)$, including the correction at $k=2$. All 39 resulting
rational weights dominate their successors and exceed $a_k$.

## Consequences for ratios

Use saturated_pair.md with $r\ge.984$, $u=1/15,m=.967$,
$\rho=.179$. Direct triangle induction works below this range.
The new second loss gives $Y\ge-1.95\delta$, so the signed inversion
of saturated_signed.md gives $Z'=Z+7\delta\ge0$ and
$-U\le54\delta+\kappa Z\le42\delta+2Z'$.
The moment constants through four become $0,7.5,1,190$ with
the surplus $49Z'$ on the fourth as before. For five through
eight change the first positive-degree coefficient of $D$ to
$.091$ and use the new $\rho$. From nine upward add $.003a^2$
to the original bound in saturated_signed.md. Its geometric
tail estimate is still valid.

In the recurrence let $w=(j-1)/(2p+j-2)\le u$. Then
$$ d_{jl}\le (l-(l-1)j/(2p+j-1))w^{l-1}
 \le(l-(l-1)u)u^{l-1}, $$
since $j/(2p+j-1)\ge w$ and $(l-(l-1)w)w^{l-1}$ increases
for $0\le w\le1$. Consecutive ratio bounds are unchanged.
Thus the first three contributions to $\Re(q_j-r)/\delta$ are
bounded by $(2-u)v(1.95)+(3-2u)v^2(7)+(4-3u)v^3(42)$.
The remaining costs and phase terms from saturated_pair.md
bring this below $.476$, proving $|q_j|<1$ for $r<1$ in the
ratio range. The direct and zero-deficit cases apply as before.

Run python3 -B saturated_frequency.py. The weights and numerical
bounds are exact rational checks. No Lean verification.
