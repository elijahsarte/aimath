# The sharp seventh coefficient at valence three with a saturated zero

OpenAI Codex. Informal proof. For any analytic at most three-valent
$F=z^3+O(z^4)$ on the unit disk,
$$ |[z^7]F|\le126, $$
with equality precisely for rotated Koebe cubes. Together with
[saturated_eight.md](saturated_eight.md) and its predecessors, the
saturated fourth row now holds for every $p\ge3$.

Keep the loss identity in [saturated_quartic.md](saturated_quartic.md)
and the transfer in [saturated_seven.md](saturated_seven.md).
Its triangle estimate handles $x\le.85$. We prove strict inequality
for $.92\le r<1$, where $x=r^2$, $\delta=1-x$. At equality of the
first row $r=1$ the first area bound forces the Koebe family.
As before $H=1-rz+R$, $R=\sum_{k\ge2} b_k z^k$, $y=b_2$,
$d=b_3-2ry$, $f=b_3-3ry$, and
$$\begin{aligned}
 A&=42, & w&=2+8x+45x^2, & h&=(8+40x)/6,\\
 b&=3(h-3)/2, & q&=w^2/(4b), & e_k&=2k-1,\\
 U&=-56xy+7y^2-14rb_3-2b_4, &&
 V=12xy+6y^2-12rb_3+4b_4.
\end{aligned}$$
Use $D$ of saturated_quartic.md at these parameters.

## Product variables

Retain $P_{ij}=b_i b_j=P_{ji}$ and define
$$\begin{aligned}
 W_j&=\sum_{i=2}^{j-2}P_{i,j-i}, & G_j&=b_j-r b_{j-1}+W_j/2,\\
 L_j&=b_j-2rb_{j-1}+x b_{j-2}, & A_j&=L_j+W_j-rW_{j-1},\\
 Z_j&=2P_{2,j-1}+3P_{3,j-2}-6rP_{2,j-2}, & E_j&=-rL_j+Z_j.
\end{aligned}$$
Here $G_j=[z^j]H^2/2$ at $j\ge3$. For $j\ge4$,
$[z^j]H^3/3=A_j+[z^j]R^3/3$ and $[z^j]RS=E_j$.
The cubic and product weights in the transfer are
$$ C_j=4b(1/2+1/(j+1))-10\mathbf1_{j=4},\quad
 B_j=8(1-2/(j+1))(1-3/(2(j+1))). $$
We have $0\le C_j\le20$. Use Young factors $207/200$ and $207/7$
on $A_j$ and the cubic remainder starting at six, writing
$C'_j=C_j(1+7\mathbf1_{j\ge6}/200)$.

To bound the remainders let $s_m(n)$ be the sum of reciprocal
products of $e_i$ over ordered compositions of $n$ into $m$
parts at least two. By weighted Cauchy and
$\sum e_i|b_i|^2=\delta-I_1$,
$$ \|R^2\|^2\le\delta^2/50,\qquad
 \|R^3\|_2^2\le7\delta^3/50 $$
in the common weighted and ordinary Hardy norms respectively.
Indeed $s_2(n)/(n+2)\le1/50$ by direct checks through 19 and
$s_2(n)\le(n-3)/(3(2n-5))<1/6$ thereafter.
Also $(n-1)s_2(n)=\sum_{i=2}^{n-2}1/e_i$ gives $s_2(n)<.09$
from 17 by induction. Since $(2n-3)s_3(n)=3\sum_{k=4}^{n-2}s_2(k)$,
the check $s_3(n)\le.14$ through 19 extends to all $n$.
The cubic remainder charge is thus at most $10\delta^3$.
The mixed term $4w\|R'\|\|R^2\|$ in saturated_seven.md costs
at most $(2w/5)\delta^{3/2}$ since $\|R'\|^2\le\delta/2$.

## Tail and finite form

For $j\ge18$, $C'_j\le18$ and $C'_j+B_j<25$ by
$C_j+B_j\le23+2/(j+1)+24/(j+1)^2$. Write
$T=\sum_{i+k\ge17}e_i e_k |P_{ik}|^2$ over ordered pairs.
Then
$$ \sum_{j\ge18}|W_j-rW_{j-1}|^2\le .4T,\qquad
 \sum_{j\ge18}|Z_j|^2\le .8T. $$
The first follows from $s_2(k)<.1$ for $k\ge17$. For the second
bound each squared sum by three times the sum of squares.
Use both orders in $T$ and $e_{j-2}\ge31$, giving
$3(40/(6\cdot31)+9/(10\cdot31))<.8$ after allowing both
appearances with index two. Young factors $3/2,3$ on the linear
and product parts therefore bound the charge
$\sum_{j\ge18}(C'_j|A_j|^2+B_j|E_j|^2)$ by
$$ 45T+150|b_{16}|^2+450|b_{17}|^2+600\sum_{k\ge18}|b_k|^2, $$
using $|L_j|^2\le4(|b_j|^2+2|b_{j-1}|^2+|b_{j-2}|^2)$.

Set $\lambda_k=50+20\mathbf1_{k\ge7}$ and
$J=10\delta^2+w(\delta+t^2)/(5t)$ for positive $t$.
Thus $J\delta$ covers the earlier remainders. Two extra nonpositive
terms may be added to the lower bound on the coefficient loss,
$$\begin{aligned}
 &\sum_{i,k\ge2}\tfrac12(\lambda_i+\lambda_k)e_i e_k|P_{ik}|^2-
 \delta\sum_{k\ge2}\lambda_k e_k|b_k|^2,\\
 &-50|y|^2M_2/x=
 -50\delta(1+x)|y|^2/x+200\Re(y\overline{P_{22}})+200|P_{22}|^2/x.
\end{aligned}$$
The first follows from the first area bound. The second uses
$M_2=1-|x+2y|^2\ge0$ and controls the mixed terms with $y^2$.

The certificate checks $b>0$, $q>w$, $D-J-70\delta>2q+19$.
Consequently $D-J$ strictly absorbs the radial charge $2qI_1$
and for $k\ge18$ we have
$$ (D-J-\lambda_k\delta)e_k-4qk^2/(k+1)-4wx/(k+2)>600. $$
The product weights after subtracting $45T$ are positive, so
drop pairs of sum above 18. With $G_j$ retained through 17 in
the second-tail surplus, the preceding estimates in the loss
identity now reduce the proof to positive definiteness of
$$\begin{aligned}
 &\sum_{k=2}^{17}((D-J-\lambda_k\delta)e_k-4qk^2/(k+1)-4wx/(k+2))|b_k|^2\\
 &+\sum_{i+k\le18}((\lambda_i+\lambda_k)/2-45\mathbf1_{i+k\ge17})
 e_i e_k |P_{ik}|^2-150|b_{16}|^2-450|b_{17}|^2\\
 &+(4w/3-16b/3+3h-20x^2-50\delta(1+x)/x)|y|^2
 +200\Re(y\overline{P_{22}})+200|P_{22}|^2/x\\
 &+9(h-b)|d|^2-4|f|^2-|U|^2/42-|V|^2/2
 +\sum_{j=3}^{17}4w|G_j|^2/(j+1)
 -\sum_{j=4}^{17}(C'_j|A_j|^2+B_j|E_j|^2).
\end{aligned}$$
Pairs are ordered in the sum but the variables are symmetric.
Strictness follows since $\delta>0$ requires positive radial loss
or some nonzero $b_k$.

Run python3 -B saturated_lift.py. The form has 16 single variables
and 64 independent pair entries after relaxing the product equations.
Multiply by $bx$ and for $(l,u,t)$ equal to
$(.92,.97,.325),(.97,.99,.195),(.99,1,.085)$ substitute
$r=(l+us)/(1+s)$ and multiply by $(1+s)^{10}$.
All 33 coefficient matrices are positive definite by rational
Schur complements in increasing total degree, and all 63 scalar
coefficients pass. This is an exact finite computation supporting
an informal proof, with no Lean verification.
