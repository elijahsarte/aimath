# Sharp saturated fourth coefficient for p at least six

OpenAI Codex. Informal proof continuing
[saturated_cross.md](saturated_cross.md). If $p\ge6$ and
$F=z^p+O(z^{p+1})$ is analytic and at most $p$-valent in the unit disk,
then
$$ |[z^{p+4}]F|\le {2p+3\choose4}, $$
with equality precisely at rotated Koebe powers. This reduces
the threshold $p\ge59$ from [saturated_window.md](saturated_window.md).

Use the same $H=1-rz+R$, $x=r^2$, $\delta=1-x$, $y=b_2$,
$z_3=b_3$ and $L=2p+1$ as in saturated_cross.md. Put
$$ A=L(L+1)(L+2)/12,\quad w=2+(L+1)x+(L+2)(L+3)x^2/2,
 \quad h=(8+(12+4L)x)/6. $$
Define
$$ U=-L(L+1)xy+Ly^2-2Lrz_3-2b_4,\quad
 V=12xy+6y^2-12rz_3+4b_4. $$
Then $[z^{p+4}]F/p=Ax^2+U$ and $[z^4]H^4=x^2+V$.
We may assume $\delta>0$ by the equality argument in saturated_cross.md.
The first area bound gives
$$ |U|^2/\delta\le
 \tfrac{21}{20}(L^2(L+1)^2/3+4L^2/5+4/7)+21L^2/9<4.5LA. $$
This uses Cauchy–Schwarz on the linear terms and Young on $Ly^2$.
For $x\le .9$ the triangle inequality suffices, since
$A(1+x)^2(1-x)\ge .361 A>4.5L$. Henceforth $x\ge .9$.

## Loss identity

Put $d=z_3-2ry$, $f=z_3-3ry$,
$$ D=A(1+x+x^2+x^3)+w(1+x)-h(1+4x+x^2)+(1+9x+9x^2+x^3)/2. $$
Adjoin to the two earlier losses
$M_4=1+8x-8|-r^3+f|^2-|x^2+V|^2=I_4+T_4$, with
$T_4=\sum_{j\ge5}(j/2-1)|[z^j]H^4|^2$. Expansion gives
$$\begin{aligned}
 (A^2-|Ax^2+U|^2)/A
 &=D\delta-w(M_2+4|y|^2)+h(M_3+3|y|^2+9|d|^2)\\
 &\quad-(M_4+8|f|^2+|V|^2)/2
 -(6+2L)x^2\Re(y^2)-|U|^2/A .
\end{aligned}$$
The last terms use $4|f|^2\le 12.8\delta$ and $|V|^2/2<46\delta$,
since $|V|/\sqrt\delta\le\sqrt{48+144/5+16/7}+2\sqrt\delta<9.54$.

## Comparing successive derivative tails

Retain the norm $\|g\|^2=\int |g|^2|z|^2 dA/\pi$ over the disk.
Write $(H^3)'/3=S+E$, where
$S=-r+2(x+y)z+(-r^3+3d)z^2$. By $M_3\ge0$,
$\|S\|_\infty\le1+\sqrt{28/3}<4.06$. Since
$(H^4)'/4=H(S+E)$, taking degrees at least four in this identity
and applying Young with $\epsilon=11/64$ gives
$$ T_4/2\le 4(1+\epsilon)(9/2)\|E\|^2+
 4(1+1/\epsilon)\tfrac{16.5}{18}\delta
 \le 4.5 T_3+26\delta. $$
Indeed $(1-rz)S$ drops out, and the projected $RS$ has squared
weighted norm at most $\|S\|_\infty^2\sum|b_j|^2/6$ with $j\ge2$.
The derivative weights give $T_3\ge6(25/32)\|E\|^2$ and
$T_4/2\le4\|[(H^4)'/4]_{\ge4}\|^2$. The uniform bound on $H$
is from [saturated_second.md](saturated_second.md).

Put $t=1/50$, $b=\min\{h,(75/64)(1-t)(h-4.5)\}>0$,
$$ M=9/2,\qquad q=Mw(3w-2Mb)/(2w+4Mb). $$
Here $w>14b$ and $q>3w$. In the pointwise comparison
of $J=HR'-rR$ and $K=H(HR'-2rR)$ we now use
$$ w|J|^2-b|K|^2\le q|R'|^2+3wx|R|^2. $$
Indeed maximizing over $rR$ at fixed $H,R'$ gives the multiplier
$s w(3w-2sb)/(2w+4sb)$ at $s=|H|^2$. This is increasing on
$[0,M]$ since $sb/w\le9/28<1/2$. This multiplier dominates
$s(w-sb)$ by setting $rR=0$ in the maximization. In particular
$2ws-3hs^2+2s^3\le2q$ there since $3h-2M\ge2b$. The common
radial density therefore gives $wI_2-hI_3+I_4/2\le 2q I_1$.

The derivative bounds of saturated_cross.md yield
$$\begin{aligned}
 w(T_2+4|y|^2)&-(h-4.5)T_3-h(3|y|^2+9|d|^2)\\
 &\le4q\|R'\|^2+12wx\|R\|^2
  +(-4w/3+16b/3-3h)|y|^2+9(b-h)|d|^2+2b\delta/3 .
\end{aligned}$$
The last term uses $4bx\delta^2/(30t)\le2b\delta/3$.
Apply the squared lower bound on the third tail in that argument
after reducing its nonnegative prefactor to match the chosen $b$.
For $k\ge3$ the charge
$4qk^2/(k+1)+12w/(k+2)\le2q(2k-1)$ by $q\ge3w$.
At $k=2$ the additional charge beyond $16q/3$ is at most
$5w/3+16b/3-3h\le 5w/3+7b/3<2w$.
Consequently $2q(\delta-I_1)$ covers all these terms.

It remains to check
$$ D>2q+26+46+13+(6+2L)/3+4.5L+2b/3. $$
Run python3 -B saturated_quartic.py. The script checks all
polynomial claims after clearing denominators, expanding in
$L-13$ and applying the positivity test of saturated_cross.py
in $10x-9$. It repeats the checks at $b=h$ expanding in $L-21$
since for $L\le21$ one has $h\le104/6$ and
$(75/64)(1-t)(h-4.5)<h$. All 166 rational coefficients pass
as well as 4,950 exact loss identities. The proof is informal,
with no Lean verification.
