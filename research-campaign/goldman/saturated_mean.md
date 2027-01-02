# Average the whole coefficient trajectory

OpenAI Codex. Informal proof of the sharp bound
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},\qquad
    j\ge1,\quad 5(j-1)\le2p-1 $$
for $F=z^p+O(z^{p+1})$ analytic and at most $p$-valent in the
disk, $p\ge2$. Only rotated Koebe powers attain equality.
This improves the factor seven in
[saturated_seventh_window.md](saturated_seventh_window.md).
The gain comes from using a single product estimate for all the
ratios involved.

## Jensen step

Keep the definitions of saturated_window.md. Write $u=1/6$,
$D=2p-1$, $w_i=(i-1)/(D+i-1)$, $\lambda_i=d_{i2}/(2u)$
with $\lambda_1=0$. Then
$$ d_{i2}=(2-i/(D+i))w_i\le1-(1+(i-1)/D)^{-2}. $$
The right side is concave in $(i-1)/D$, whose mean over $1\le i\le j$
is at most $1/10$. Thus $\bar\lambda\le\sigma=63/121$.
All weights are in $[0,1]$. By the consecutive comparison of
saturated_pair.md we have $d_{il}\le\lambda_i l u^{l-1}$
for every $l\ge2$. We also retain the original estimate
$d_{il}\le(l-(l-1)u)u^{l-1}$ from saturated_frequency.md.

For $r\le.935$ the original strict induction works since the
second bound gives squared Cauchy cost below $(1-r)/(1+r)$.
Now suppose $.935\le r<1$. In each radial interval as below the
second bound proves by induction that $|q_i-r|\le b\sqrt\delta$
and $|q_i|\ge m>0$. Define $v\ge u/m$ and let $U$ and $V$ be
the upper Cauchy norms from size(v,u=0), square-rooted, respectively
without and with phase factors. The first estimate yields
$|q_i-r|\le\lambda_i U\sqrt\delta$ and a phase replacement price
$\le\lambda_i\delta\phi$ with $\phi=1.01Vb/m$. Each reciprocal
ratio deviates from its normalized phase by at most
$1.01 b\sqrt\delta/m$ in unit-circle distance to 1.

It suffices to prove $\Re(q_i-r)\le\lambda_i C\delta$ with
$$ \sigma(2C+bU)<1. $$
Indeed $|q_i|^2\le r^2+\lambda_i(2C+bU)\delta$ and hence the
arithmetic mean of the squares is below one. Their product
$|A_j|^2$ is therefore below one by AM–GM. At zero deficit
the equality family follows as before.

## Moderate deficits

Use the 15 intervals of direct() in saturated_mean.py from $.935$
to $.999$, with $b=.215,.207,.200$ starting at $.935,.960,.980$.
For $R\le r\le X$ let $m=R-b\sqrt{1-R^2}$ with square root
rounded upward to the next millionth and $v=u/m$.
One choice of $C$ is $U/\sqrt{1-X^2}$ directly by Cauchy.
Alternatively apply the cubic comparison in saturated_eighth_window.md
with $L=9.5$, $t_*=(L-1-R^2)/(4R^2)$ and its $g(t)$.
The proof of that comparison uses only $r>0$ for the bound at
$t<0$, and $1+R^2-.16>0$ for the upper polynomial at $t\ge0$.
For $0\le t\le t_*$ use
$$ f(t)=2vt+3v^2 g(t),\qquad
 f(t)\le f(t_*)+\frac{\min(0,f'(t_*))^2}{4\beta Rv^2} $$
where $\beta=4.55$ since the coefficient of $t^2$ is
$-\beta Rv^2$. The maximum of this bound, $2vt_*$ and
$3v^2/R^3$ bounds the real charge through degree three after
factoring out $\lambda_i\delta$. Add $\phi$ and the Cauchy
tail starting at degree four divided by $\sqrt{1-X^2}$.
The smaller admissible $C$ gives margin exceeding $.097$ in
the Jensen test throughout.

## Near equality

Take $r\ge.999$, $b=.19$, $\rho=.045>\sqrt\delta$,
$m=.999-b\rho$, $v=.169$, $M=4.17$ by radius $.9$.
The Abel mass in saturated_kernel.md is now at most $\lambda_i$.
The second partial sum costs at most
$2v(9.5-1-.999^2)/(4(.999)^2)$. For the remaining orders
use the radial Taylor argument of saturated_seventh_window.md.
Through order 24 the monomial saving is $.21$, the cap after
its removal $.63$, and derivative allowances $.39,.30,.31$.
The radial third derivatives have bounds 8 and 6 respectively,
and the second derivative for the mixed term is at most 1.6.
The norm allowances are $.59,.34,.83,.43$ with $\eta=.023$.
From order 25 the tail estimate gives the same $.0002$ cap.

The matrix row bounds are 4 at the first row and $.81(2i-1)$
on subsequent rows. Use Young weight $1/10$ at the first and
one elsewhere. For efficient exact estimates regroup the matrix
$T$ in saturated_kernel.md before the large-row comparison.
Writing $l=a-1,d=j-i\ge0$, the contribution at fixed $a$
after dividing by $a$ is
$$ (l-1){2l\choose l+d}-
 \sum_{h=d+1}^l \frac{2h(h-d)}{i+h}{l\choose h}{l\choose h-d}. $$
This is its earlier formula using the mean $(l+d)/2$.
Sum the weighted numerators for each $h$ separately before
taking absolute values. At rows from 30 onward the second
matrix vanishes and $i+h\ge30$ even for the transposed entries
since $h>d$. Twice the resulting row bound covers both sides
of the diagonal. The exact rows below 30 peak below $.803$
after normalization, excluding the first. The resulting
$C$ after phase satisfies the Jensen test with margin over $.225$.

Run python3 -B saturated_mean.py. All inequalities and 22
polynomial checks use rational arithmetic. No Lean certification.
