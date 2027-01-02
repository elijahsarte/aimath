# The sharp third saturated coefficient for every valence

OpenAI Codex. Informal proof completing the third row in
[saturated_four.md](saturated_four.md). For any integer $p\ge2$
and any analytic at most $p$-valent $F=z^p+O(z^{p+1})$ on the disk,
$$ |[z^{p+3}]F|\le {2p+2\choose3}, $$
with equality precisely for $F=z^p/(1-\omega z)^{2p}$, $|\omega|=1$.
This includes the two remaining cases $p=2,3$ with bounds 20 and 56.

Use $H=1-rz+R$ with $R=\sum_{k\ge2}b_k z^k$, $y=b_2,z_3=b_3$,
$x=r^2$, $\delta=1-x$, $L=2p+1$, $A=L(L+1)/3$, $w=1+(L+2)x$.
Retain the deficits $M_i=I_i+T_i$ and the weighted Bergman norm of
saturated_four.md. By [saturated_third.md](saturated_third.md) we
need only bound
$$ wM_2-\tfrac23 M_3+(4w-2)|y|^2-6|z_3-2ry|^2+
 (4/A)|Lr y+z_3|^2 < D_0\delta, $$
$$ D_0=A(1+x+x^2)+w(1+x)-\tfrac23(1+4x+x^2) $$
when $\delta>0$. For zero deficit the signed area estimate already
gives the equality family. Put $t=1/100$, $b=(25/32)(1-t)$ and
$q=w^2/b$. The two radial losses satisfy
$w I_2-\tfrac23 I_3\le w^2 I_1/2\le q I_1/2$
by $2ws-2s^2\le w^2/2$ at every modulus in the common density.

## Common derivative and tail

Write
$$ J=HR'-rR,\qquad K=H(HR'-2rR). $$
The coefficients of $J$ from degree two onwards agree with
$(H^2)'/2$. Those of $K+rR^2$ from degree three onwards agree
with $(H^3)'/3$, since $H^2=(1-rz)^2+2HR-R^2$. Use the same
derivative norm comparisons as in saturated_four.md. Removing
the low terms gives
$$ T_2\le 4\left(\|J\|^2-\tfrac43|y|^2\right), $$
$$ \tfrac23 T_3\ge 4b\left(\|K\|^2-\tfrac43|y|^2-
 \tfrac14|3z_3-6ry|^2\right)-\tfrac{4b}{t}x\|R^2\|^2. $$
Indeed the second inequality uses the factor $25/32$ and
$|u+v|^2\ge(1-t)|u|^2-(1/t-1)|v|^2$. The useful cancellation
is pointwise,
$$ |J|^2=\Re\bigl(HR'\overline{(HR'-2rR)}\bigr)+x|R|^2
 \le |R'||K|+x|R|^2, $$
so $4w\|J\|^2-4b\|K\|^2\le q\|R'\|^2+4wx\|R\|^2$.
All norms are finite by the first signed area estimate and the
uniform bound on $H$ of saturated_second.md.

Also $\|R^2\|^2\le\delta^2/30$. In each degree $n\ge4$ apply
Cauchy–Schwarz to the convolution with weights
$(2i-1)(2n-2i-1)$ for $2\le i\le n-2$. Each is at least
$3(2n-5)$. After the weighted norm factor the sum of reciprocal
weights is at most $(n-3)/(3(2n-5)(n+2))\le1/30$.
Sum the squared weighted terms using
$\sum_{k\ge2}(2k-1)|b_k|^2=\delta-I_1$.

## Uniform certificate

Set $D=D_0-4bx(1-x)/(30t)$. For $k\ge4$,
$$ q k^2/(k+1)+4wx/(k+2)\le (q/2)(2k-1), $$
since $q\ge7wx$ and $7(k-1)(k+2)\ge8(k+1)$.
The charges on $y,z_3$ have coefficients
$$ Y=4q/3-16w/3+wx+4w-2+4b(4/3+9x)-24x+4L^2x/A, $$
$$ Z=9q/4+4wx/5+9b-6+4/A,\qquad
 C=(12-18b+4L/A)^2 x $$
with mixed term bounded by $2\sqrt C |yz_3|$.
It suffices to have
$$ D-q/2>0,\quad 3D-Y>0,\quad 5D-Z>0,\quad
 (3D-Y)(5D-Z)>C. $$
Indeed this absorbs every charge strictly against $D\delta$.
Run python3 -B saturated_cross.py. It clears the factors $A$,
expands in $L-5$, then checks each coefficient polynomial $P(x)$
by positivity of every coefficient of
$(1+s)^{\deg P} P(s/(1+s))$. The leading term also checks $x=1$.
All 84 rational coefficients pass. The finite checks are exact,
and the analytic proof has no Lean verification.
