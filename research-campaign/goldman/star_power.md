# A power-size range for the missing order

OpenAI Codex. **Proposed informal theorem for independent audit.**
For some absolute $\epsilon>0$ and all sufficiently large integers
$p$, the Goodman inequalities hold in every row for functions of
vanishing order at least $p-p^\epsilon$. We give no effective
threshold. The unrestricted conjecture and small valences remain
open. The argument uses the earlier informal angular, saddle and
radial estimates of this campaign.

Otherwise choose strict failures with $p\to\infty$ and defect
$d=p^{o(1)}$, by taking $\epsilon=1/j$ and $p\ge j$. As in
star_log.md use strict dilations, exclude $d=0$ by star_all.md
and use the notation $n=2p,m,N_j,v,\mu_i,R,Z,M$ of
star_defect.md. The estimates use a variable $K=p^{o(1)}\ge1$.
It can absorb fixed powers of $d$ but **cannot** absorb $2^d$.
The comparison weights satisfy
$$ \mu_i=w_i(1+O(K/p)),\qquad
 w_i=\frac{m}{(m+i)i!},\qquad 0\le i\le d. $$
Use $\|q\|=\sum |q_i|/i!$, hence $R\le K\|q\|$ and
$\|q\|\le K R$.

## Retain the cancellations by differentiating first

Write $F=z^p T(1/(nz))e^{A(nz)}$ with $T$ polynomial of degree
at most $d$, $A(0)=0$. Normalize $a_j=[u^j]e^{A(u)}$ and
$b'_j=[u^j]e^{-A(u)}$. Triangular inversion gives
$$ q_i=\sum_{k\ge i} T_k a_{k-i},\qquad
 T_k=\sum_{i\ge k} q_i b'_{i-k}. $$
For $C=n^m/N_m$ this gives $M=\sum q_i C_i(A)$, where
$$ C_i(A)=C\sum_{j=0}^i b'_j a_{m+i-j}. $$
Directly using absolute values here costs up to exponential
loss in $d$. Instead differentiate with respect to $A_l$:
$$ \partial_l C_i=C\sum_{r=0}^{\min(i,l-1)}
                 b'_{i-r} a_{m-l+r}. \tag{1} $$
Negative indices are zero. Indeed all other terms cancel between
the derivative of the exponential and the derivative of its inverse.

Assume $A_1=s\in[0,1+K/p]$ after rotation,
$|A_l|\le C_0^l n^{1-l}$ for $l\ge2$, with fixed $C_0$.
For $J=m+d$, $m\le p^{1/10}$, the factorial estimate (2)
of star_log.md applies through $J$, since the terms beyond the
linear one cost $O(J^2/p)$ in the absolute series norm at $J$.
In particular $|a_j|,|b'_j|\le 2/j!$ for $j\le J$. On just
$j\le d$ the error from the pure linear exponent after factorial
normalization is at most $K/p$, independent of $m$.
Here and below the same bounds apply along straight segments
between permitted exponents.

In the small-row range (1) now costs
$i!|\partial_l C_i|\le4l J^l$ since $C\le m!$.
At $A=su$ the exact value is
$(-1)^i(C/m!)w_i s^{m+i}$ by partial binomial summation. Thus
$$ i!|C_i(A)-(-1)^i w_i s^{m+i}|\le K p^{-4/5}. \tag{2} $$
For all rows, inversion on indices up to $d$ gives instead
$$ |T_k|\le 2d^k\|q\|, \tag{3} $$
using $i!/(i-k)!\le d^k$. Neither bound requires $2^d$.

## All roots are on the small scale

Use the Blaschke representation in star_outer.md, absorbing
the denominator factors into $e^A$. Thus
$$ T(u)=a u^h\prod_{j=1}^{d-h}(1-n\alpha_j u),\qquad
 A(u)=L_{\rm out}(u/n)-\sum_j\log(1-\bar\alpha_j u/n). $$
Here $h$ counts missing zeros, $a$ absorbs the constant, and
$\alpha_j$ are the displaced roots. Normalize $R=1$, rotate to
make $s$ nonnegative, and apply the coefficient bounds there
on radius $1/2$. They give precisely the assumptions on $A$.
In particular $\|q\|\le K$.

For $m\le p^{1/10}$ failure and (2) give
$|1-s|\le Kp^{-4/5}$, since for $s\le1$ all $s^{m+i}\le s$.
Therefore $|Z|\ge1-Kp^{-7/10}$. Inversion at $k=0$ gives
$$ T_0=\sum_i (-1)^i q_i/i! + O(Kp^{-4/5}), $$
by the $d$-degree factorial estimate. Rotate the signed sum by
$e^{-i\arg Z}$. The loss from replacing each modulus by its
rotated real part with weights $1/i!$ is at most $Kp^{-7/10}$
since these weights are at most $K\mu_i$. Thus $|T_0|\ge1-o(1)$.
There are no missing factors, and (3) implies the polynomial
has no zero on $|u|\le1/K'$ for some $K'=p^{o(1)}$, by summing
a geometric series. This yields $n|\alpha_j|\le K'$.

For $m\ge p^{1/10}$ retain the Poisson minimum at each zero in
the boundary flux argument of star_outer.md. Writing
$r_j=|\alpha_j|$ and $D=h+\sum_j2r_j/(1+r_j)$, the derivative
of the outer star is bounded by
$p\pi-(p-D)x$ since the Poisson derivative is at least
$(1-r_j)/(1+r_j)$. Thus use the same comparison with $D$
in place of $d$ in the exponent of $1+v$. This gives
$$ |M|\le 4e^{2h+4\sum r_j}|a|(nv)^{-h}
                    \prod_j(1+r_j/v). $$
By (3), $|T|\le K$ on $|u|=1/(2d)$. Jensen on that circle
gives
$$ |a|(2d)^{-h}\prod_j\max(1,nr_j/(2d))\le K. $$
Combining, each missing root costs $2e^2d/(nv)$, and each
actual root contributes at most
$$ e^{4r_j}\min(1,2d/(nr_j))(1+r_j/v). $$
For $r_j\le p^{-1/2}$ this is $\le1+K p^{-1/10}$ by distributing
the minimum. For larger roots it is at most $K p^{-1/10}$.
The product of any subset of these factors is bounded, since
$d=p^{o(1)}$. Failure therefore excludes missing roots and
forces $nr_j\le K$ for every $j$, by the bound
$e^4(2d/(nr_j)+2d/(nv))$. Substitution in the original
coefficient bound gives $|a|\ge1/K$, and (3) gives $|a|\le K$.

## Phase and energy control

Renormalize as in star_defect.md to $F=z^p B H^{-n}$, with
$H'(0)=-s\le0$, $L=-2\log H$, $P=-2\log(1-z)$ and
$B=\prod(1-\alpha_j/z)(1-\bar\alpha_j z)$.
This changes $R$ only by the factor $1/|a|$, so
$1/K\le R\le K$ and $\|q\|\le K$. The modulus of the
linear slope changes by at most $K/p^2$. Write
$A(u)=p L(u/n)$, $A_*(u)=pP(u/n)$ and $t_k=n^k B_{-k}$.
The inversion for $T_k$ now holds for $t_k$ since the positive
Laurent modes do not contribute to $q$. In particular (3)
gives $|t_k|\le K d^k$. We have $t_0=1+O(K/p^2)$ directly
from the product and $\sum |\alpha_j|\le K/p$.
Put
$$ Y=\max_{0\le k\le d} |\Im t_k|/d^k. $$
On fixed closed annuli $B-1$ costs $K/p$ and its odd part costs
$K Y/p$, including any fixed number of derivatives. As in
star_log.md, the geometric sums absorb the polynomial derivative
bounds and the fixed exponentials in the mode index, since
$d/n\to0$. Thus (2) of star_one.md holds with **absolute**
constants and $\theta\le K Y/p$, $e=1-s$, $E$ and
$\eta=|e|+E$ as there. In particular
$$ e\ge c\eta-KY^2/p^2. \tag{4} $$

Put $\Delta=R-|Z|$, $\phi=\arg Z$ (zero if undefined).
Then
$$ \|\Im(e^{-i\phi}q)\|\le K\sqrt\Delta,\qquad
 Y+\|\Im q\|+|\sin\phi|
      \le K(\sqrt\Delta+\sqrt E/p). \tag{5} $$
The first follows by weighted Cauchy after rationalizing the
modulus deficits. For the second, the factorial bound at degree
$d$ gives $j!|\Im b'_j|\le K\sqrt E/p$ since the imaginary
perturbation in the exponent starts at degree two. Thus (3)
applied separately to the two parts bounds
$|\Im(e^{-i\phi}t_k)|/d^k$ by the same right side. Use $k=0$
and $t_0\ge1$ real for the angle and then undo the rotation.
