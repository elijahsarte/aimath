# Fourth saturated coefficient at valence four

OpenAI Codex. Informal proof. For $F=z^4+O(z^5)$ analytic
at most four-valent on the disk, $|[z^8]F|\le330$ with equality
exactly for a Koebe fourth power.

Use [saturated_quartic.md](saturated_quartic.md) at $L=9,A=165/2$.
Its bound on $|U|^2$ holds here and the same triangle argument
covers $x\le .84$, since $(1+x)^2(1-x)\ge .16(1.84)^2$ in
this range. For the remainder let $.91\le r\le1$, $x=r^2$.
Use the derivative transfer
$T_4/2\le(63/20)T_3+18\delta$ of
[saturated_five.md](saturated_five.md).

## Retain low derivative entries

Set $c=(3/2)(h-63/20)$, $b=(49/50)(17/20)c$, $q=w^2/(4b)$.
Use the squared norm with degree $j-1$ weight $1/(j+1)$ as
in [saturated_cross.md](saturated_cross.md).
In bounding $T_2$ by that norm the exact excess weight before
the factor four is $1/(j^2(j+1))$. Taking only $j=3$
therefore subtracts $w|z_3-r y|^2$ from the upper charge on
$wT_2$, since $[z^3]H^2/2=z_3-r y$.

For $T_3$ use the same estimate as in saturated_cross.md, but
replace the derivative weight factor $25/32$ by $17/20$.
This is valid starting at $j=6$ since
$(1-3/(2j))(1+1/j)$ increases. For $j=4,5$ add back the exact
excess charges
$$ C_4|x y-2rz_3+b_4+y^2|^2+
 C_5|x z_3-2rb_4+b_5+2y z_3-r y^2|^2, $$
where $C_4=(64/5)c(17/20-25/32)$ and
$C_5=(100/6)c(17/20-21/25)$. These follow directly from
$[z^j]H^3/3$. Use Young factors $6/5$ on the linear terms and
$6$ on the nonlinear terms here and for $U,V$. Since
$|2y z_3-r y^2|\le2\delta/3$ by the first area estimate, all
nonlinear terms together with the earlier $R^2$ norm correction
and fourth-tail transfer cost at most $B\delta$ with
$$ B=18+(20/3)bx(1-x)+\tfrac69(81/A+18+C_4+4C_5)(1-x). $$

## Remaining quadratic form

Use $4w\|J\|^2-4b\|K\|^2\le 4q\|R'\|^2+4wx\|R\|^2$
from saturated_cross.md. The corresponding radial charge is at
most $2qI_1$ since $3h-9\ge2b$ and $s(w-bs)\le q$. The
certificate checks $h>b>0$, $D-B>2q$ and $q>2w$.
Thus all coefficients with $k\ge6$ are absorbed via
$4qk^2/(k+1)+4wx/(k+2)\le 2q(2k-1)$. For $2\le k\le5$
the remaining quadratic form to prove positive definite is
$$\begin{aligned}
 &\sum_{k=2}^5\left((D-B)(2k-1)-4qk^2/(k+1)-4wx/(k+2)\right)|b_k|^2\\
 &+(4w/3-16b/3+3h-24x^2)|y|^2+9(h-b)|d|^2-4|f|^2
   +w|z_3-ry|^2\\
 &-\tfrac65\bigl(|U_{lin}|^2/A+|V_{lin}|^2/2+
 C_4|xy-2rz_3+b_4|^2+C_5|xz_3-2rb_4+b_5|^2\bigr).
\end{aligned}$$
The linear subscripts remove only the $y^2$ terms.
Run python3 -B saturated_eight.py. The script multiplies by
$b$ and checks all leading principal minors by the earlier exact
polynomial test in $(r-.91)/.09$. No Lean verification.
