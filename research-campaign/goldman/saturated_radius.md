# An angular radius estimate in the negative quadratic regime

OpenAI Codex. Informal proof. If $F=z^p+O(z^{p+1})$ is analytic
and at most $p$-valent on the disk with $p\ge2$, then
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},\qquad j\ge1,\quad
 12(j-1)\le2p-1, $$
with equality precisely for rotated Koebe powers. This improves
[saturated_fourth_transfer.md](saturated_fourth_transfer.md).
We sharpen the leading loss by coupling the radius argument to
the sign of the second coefficient.

## Improving the support estimate where needed

Assume $.985\le r<1$. Write $b_2=Y+iT$. Assume in this section
that $Y\le-1.77\delta$. By saturated_frequency.md,
$Y\ge-1.95\delta>-.06$. Put $a=4/5$, $A=.103$. Then
$\sum_{k\ge3}a^{2k}/(2k-1)<A$. On writing
$z=-a e^{i\theta}$ and $u_0=1-\cos\theta$, one obtains
$$ |1-rz+b_2 z^2|^2\le L^2-Bu_0+a^4 T^2+
 2a^2(2+a)|T|\sqrt{2u_0}, $$
where $L=1+ra+a^2 Y$ and $B=2(.985)a-2a^2(4+a)(.06)>0$.
Indeed $1-\cos(2\theta)\le4u_0$ and
$|\sin(2\theta)|\le2|\sin\theta|$. Maximizing over
$\sqrt{u_0}$ adds at most $2a^4(2+a)^2T^2/B$.
Since $a^4(1+2(2+a)^2/B)<4L$ the modulus is at most $L+2T^2$.

The remaining tail of $H$ costs at most
$\sqrt{A(\delta-3T^2)}\le\sqrt{A\delta}-2T^2$ by
the first area bound and $9A>16\delta$. Consequently
$$ |H(z)|\le1+a+\sqrt{A\delta}-(a/2+1.77a^2)\delta
 \le1+a+\frac{A}{4(a/2+1.77a^2)}<\sqrt{4.13a}. $$
As in saturated_second.md all values of modulus below $4.13^{-p}$
are exhausted by the image inside this circle. The outer annulus
bound and maximum modulus give $|H|^2\le4.13$ throughout the disk
and the common density gives $I_2\le8.26 I_1$.

The frequency calculation in saturated_frequency.md therefore
works with $4.13$ replacing $9/2$ and $8.8$ replacing $9.5$.
The tail uses the same $1.03/k$ and the finite recurrence is
recomputed from its new endpoint down to two. Hence
$$ -Y\le \frac{8.8-1-r^2}{4r^2}\delta<1.77\delta, $$
contradicting the assumption. Thus **all** functions in this
range satisfy the improved bound on $Y$. The stronger multiplier
bound only held under the contradictory assumption, so we keep
the original $9/2$ for the remaining moments.

## Completing the recurrence

Use $u=1/13$, $m=.969$, $v=u/m$, $s=v/(1-v)^2$.
The Cauchy induction in saturated_fourth_transfer.md works
at cutoff $.985$ with $b=.089$. Take $\rho=.173$, and extend
the coefficients of $D$ in saturated_pair.md through degree 16.
Use $.087$ at one, the existing coefficients through eight, then
$(243,230,219,209,200,193,186,180)/1000$.

Now $Z'=Z+6.5\delta\ge0$ and the fourth transfer gives
$y_4\le(189/20)y_3+35\delta$. As in saturated_fourth_transfer.md
this implies $y_4\le27\delta+(189/4)Z'$ and
$-U\le18\delta+(7/4)Z'$. The $Z'$ coefficient test gives
an upper bound $.944<1$. Use moment constants $0,7,1,27$
through four and all the paired estimates of saturated_pair.md
for $a=6,8,10,12,14,16$. Indeed $\lambda_a<7$ and $7s<1$.
For 17 through 19 add $.002a^2$ to the original saturated_signed.md
bounds since $(1-r)/(1+r)<.008$. From 20 on use the same envelope
with geometric ratio below $3/5$. The moment contribution from
$l\ge5$ is below $.05\delta$. Including low terms
$$ ((2-u)v(1.77)+(3-2u)v^2(6.5)+(4-3u)v^3(18))\delta $$
and the phase charge gives $\Re(q_j-r)<.482\delta$ for
$.985\le r<1$, proving the result since $.964+b^2<1$.
The small $r$ and zero deficit cases apply as before.

Run python3 -B saturated_radius.py. The verification is exact
rational arithmetic and the analysis remains informal.
