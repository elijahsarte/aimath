# The third saturated row for p at least five

OpenAI Codex. Informal theorem for an analytic at most $p$-valent
function $F=z^p+O(z^{p+1})$ in the disk. For all $p\ge5$ we have
$$ |[z^{p+3}]F|\le \binom{2p+2}3, $$
with equality precisely at the Koebe powers. This extends the
third row below the threshold $p=40$ in saturated_window.md.

Use [saturated_second.md](saturated_second.md) with $b_1=-r$,
$x=r^2$, $\delta=1-x$, $y=b_2$, $z_3=b_3$. Refine its estimate
(3) to
$$ M_2+4|y|^2\le(54/5)\delta,\qquad M_2=1-|x+2y|^2. \tag{1} $$
Indeed, in (2) of that note the charge on $|b_2|^2$ including
the $4|y|^2$ here is $162/5$. For $k\ge3$ the charge is
$(108/5)k^2/(k+1)+24/(k+2)\le(54/5)(2k-1)$ because
$54(k-1)(k+2)\ge120(k+1)$. The first radial deficit has charge
at most nine. This proves (1) in the sharper form needed here.

The third signed area deficit is also nonnegative. In particular
with $d=-r^3-6r y+3z_3$, the cubic coefficient of $H^3$,
$$ M_3=1+3x-3|x+y|^2-|d|^2\ge0. $$
This uses only the first four terms in the signed area sum, the
others having negative weights.

Let $L=2p+1$, $A=L(L+1)/3$, $w=1+(L+2)x$. Our target is
$|Y|\le A$ where $Y=[z^{p+3}]F/p=A r^3-2L r y-2z_3$.
Expanding the two squared losses gives the exact identity
$$\begin{aligned}
 \frac{A^2-|Y|^2}{A}
 &=\delta\left(A(1+x+x^2)+w(1+x)-\frac23(1+4x+x^2)\right)\\
 &\quad-w(M_2+4|y|^2)+2|y|^2
       +\frac23M_3+6|z_3-2r y|^2-\frac4A|Lr y+z_3|^2 .
\end{aligned}$$
In particular the otherwise uncontrolled real part of the cubic
perturbation has a favorable sign after the second and third
deficits are combined.

Assume $\delta>0$. By $3|y|^2+5|z_3|^2\le\delta$ we have
$|Lr y+z_3|^2\le(L^2 x/3+1/5)\delta$. If $x\le19/20$ the
triangle inequality now suffices since
$$ A^2(1+x/2)^2(1-x)>4(L^2 x/3+1/5). $$
Here $1-x^{3/2}\ge(1-x)(1+x/2)$ by $\sqrt x\le1$.
The left factor $(1+x/2)^2(1-x)$ decreases on $[0,1]$ and
$A^2/L^2$ increases with $L$, so it suffices to check $x=19/20,L=11$.

For $19/20\le x\le1$ the displayed loss identity and (1) give
$$ \frac{A^2-|Y|^2}{A\delta}\ge
 A(1+x+x^2)+w(1+x-54/5)-\tfrac23(1+4x+x^2)
 -\tfrac4A(L^2 x/3+1/5)>0. $$
After multiplying by $A$ the right-hand polynomial in
$L-11,x-19/20$ has nonnegative coefficients and constant $261/100$.
This is checked by exact polynomial arithmetic in saturated_third.py.
The case $\delta=0$ again forces the claimed equality family.

The script also checks the charge inequality after shifting $k$
by three and tests the loss identity on rational complex data.
No Lean verification.
