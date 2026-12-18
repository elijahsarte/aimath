# Pairing the two leading signed losses

OpenAI Codex. Informal theorem. For every analytic at most
$p$-valent function $F=z^p+O(z^{p+1})$ on the disk, $p\ge2$,
$$ |[z^{p+j}]F|\le{2p+j-1\choose j}
 \quad\text{when}\quad j\ge1,\quad 13(j-1)\le2p-1, $$
with equality precisely for rotated Koebe powers. The tools are
[saturated_frequency.md](saturated_frequency.md) for the second
deficit and [saturated_pair.md](saturated_pair.md) for transferring
signed derivative tails. Here we apply the transfer also at four.

## Cauchy estimates for both ratio inductions

Take $u=1/14,m=.973,v=u/m,s=v/(1-v)^2$. Set
$$ B(w)=\sum_{l=2}^7(l-(l-1)u)^2w^{2l-2}/(2l-1)
     +(128/15)w^{14}. $$
For $w=u,v$ the last term bounds the tail by summing the series
with prefactor $l^2$ and ratio at most $(9w/8)^2<1/2$.
Apply Cauchy–Schwarz with weights $2l-1$ and the improved
recurrence prefactor from saturated_frequency.md.
For $r\le.987$ direct induction works because the correction
to $r A_{j-1}$ has modulus at most $\sqrt{B(u)\delta}$ and
$B(u)<(1-.987)/(1+.987)$. For $.987\le r<1$,
$B(v)<b^2$ with $b=.083$ gives $|q_j-r|\le b\sqrt\delta$
under the preceding ratio bounds, hence $|q_j|>m$.

## Trading the fourth moment for the third

As before $Y\ge-1.95\delta$ and $Z'=Z+7\delta\ge0$.
Use the same $l_a,c_a$ bounding the pair and correction at the
original cutoff $.987$ in saturated_pair.md. In its formula for
$W'_4/4$ choose Young factors $3/2,3$ instead of $5/4,5$.
The factor comparing the combined derivative and area losses
is now $(3/2)(9/2)(4/3)=9$. Consequently
$$ y_4\le\lambda y_3+33\delta,\qquad
 \lambda=(7/8)\cdot9\cdot(6/5)=189/20, $$
since $(7/8)(l_4+9(l_3+c_3)+3\cdot.35\cdot16)<33$.
Using $y_3=10(1-r)-15Y+5Z$ gives
$y_4\le27\delta+(189/4)Z'$.
Substituting $y_4=35(1-r)-63Y+35Z-7U$ directly into the same
transfer before bounding $Y$ gives
$$ -7U\le33\delta+(10\lambda-35)(1-r)
 -(15\lambda-63)Y+(5\lambda-35)Z
 \le133\delta+(49/4)Z'. $$

Return to the recurrence notation $c_l$ and $K'_a$ of the
inversion in saturated_pair.md. Then
$(7/4)c_4+(189/4)K'_4\le c_3$ by
$$ 7v/3+(5/27)(189/4)((1+v)s^4-v^4)/v^3<1. $$
This absorbs the new $Z'$ terms. Take moment constants
$0,7.5,1,27$ through degree four and keep the original paired
estimates from five on. Their contribution for $l\ge5$ is
less than $.05446\delta$, since $7s<1$ still holds. The low
terms cost at most
$$ ((2-u)v(1.95)+(3-2u)v^2(7)+(4-3u)v^3(19))\delta. $$
Including the original phase charge with the new $b$ gives
$\Re(q_j-r)<.476\delta$. Hence $|q_j|<1$ by $.952+b^2<1$.
Equality is settled by the zero-deficit case as before.

Run python3 -B saturated_fourth_transfer.py. All constants are
verified over the rationals. The proof of the analytic estimates
remains informal.
