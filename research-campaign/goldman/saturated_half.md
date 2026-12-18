# A signed bootstrap and the fourth Abel mass

OpenAI Codex. For analytic at most $p$-valent $F=z^p+O(z^{p+1})$ on
the disk with $p\ge2$, the sharp coefficient bound is
$$ |[z^{p+j}]F|\le{2p+j-1\choose j},\qquad
 j\ge1,\qquad 7(j-1)\le2(2p-1). $$
Only rotated Koebe powers attain equality. Informal proof extending
[saturated_average.md](saturated_average.md). Rows one through four
follow from saturated_second.md, saturated_cross.md and
saturated_quartic.md, since $j=4$ requires $p\ge6$.
Henceforth $j\ge5$.

Set $u=2/9$ and use the majorants
$$ s_i=(i-1)/(j-1),\quad a_i=9s_i/(7+2s_i),\quad
 \lambda_i=a_i(1-a_i/9). $$
Then $w_i\le ua_i$ and $d_{i2}\le2u\lambda_i$. The mean of
$\lambda$ is at most $A=1/2$. Indeed the majorant as a function
of $s$ is $(9/4)(1-49/(7+2s)^2)$, concave with integral $1/2$.
The trapezoidal mean is therefore at most $1/2$, and adding the
missing endpoint half weights does not increase this bound since
the mean of the two endpoints is $4/9$.
The respective means of $\lambda^2,\lambda a^2,\lambda a$ are
below $B=.336,C=.31,E=.37$ by direct checks through 114 and
the 1000-step integral argument with extra $1/115$ thereafter.

## Moderate deficits

Direct induction applies up to $.894$. For each interval $[R,X]$
in direct() split by the sign of $t=-\Re b_2/\delta$. For $t<0$
use the modulus estimate of saturated_average.md. For $t\ge0$
the term involving $(1+R^2)/(4R^2)$ is dropped in the induction
because its real cost, after separating phases, is nonpositive.
Write $m$ for the corresponding lower bound, $w=u/m$.
Use the same norms $U,V$ at $w$ and phase price $\phi=1.02UV/m$.
The squared-mean test now keeps $r\le X$, requiring
$$ 2XP+BU^2<1 $$
for the mean real shift in units of $\delta$ bounded by $P$.

We may always use $P=AU/\sqrt{1-X^2}$. Alternatively, use
$$ P=P_3+B\phi+C\sqrt{\mathrm{size}(w,4,u=0)/(1-X^2)}. $$
The averaged degree-three weight is at most $3Ew^2$, retaining
$a_i$ through the successive ratio comparison. For $t<0$ take
$P_3=3Ew^2/R^3$. For $t\ge0$ and $R\ge.959$ the angular bound
of saturated_seventh_window.md applies by the explicit interval
checks, giving $t\le t_*$ rounded up to the next $.0001$.
Thus $P_3$ is bounded by the maximum of
$2Awt+3Ew^2\max(0,g(t))$ over $[0,t_*]$, with the cubic
comparison polynomial of saturated_eighth_window.md.
Use $(A^2/E)\,\mathrm{cubic}(R,wE/A,t_*)$ from saturated_average.py
as an upper bound by rescaling. Through $.9975$ the smallest
margin exceeds $.0041$ over 127 intervals and both signs.

## Near equality

Above $.9975$ use the unconditional modulus $m$, $v=.225\ge u/m$,
$\rho=.071$, $M=4.24$ by radius $.9$. We have second loss
$2M+.54$ by the positive slack from young(M) in
saturated_seventh_window.py, dropping its optional additional
Young square. Hence set $R=.9975$ and
$t_*=(2M+.54-1-R^2)/(4R^2)$. The second and third Abel partial
sums of saturated_kernel.md cost at most
$G\delta=\mathrm{cubic}(R,v,t_*)\delta$.

For higher sums use the radial Taylor argument with a sharper
disk norm. Let $W=H-(1-z)=(1-r)z+W_0$ where $W_0$ starts at
degree two. In units of $\sqrt\delta$ use $h=.59,j_0=.34,d=.83$
for boundary, disk and disk derivative norms of $W$ and
$\eta=.036$ for its first coefficient. The boundary norm of
$W_0^2$ is at most $.39\delta$ as before, yielding
$\|W^2\|_{\partial}\le .44\delta$. Since disk norms of functions
starting at degree $n$ are at most $1/\sqrt{n+1}$ times their
boundary norms, we obtain
$$ \|W^2\|_{\rm disk}
 \le(.39/\sqrt5+\eta h+\eta^2/\sqrt3)\delta<.20\delta. $$
Thus with radial derivative bounds $2L$ on the second derivative
of $f'$ and $J,K'$ on the third derivatives of $f,f'$ respectively,
the nonlinear cost in units of $\delta$ is at most
$$ \rho(.44Jh/6+.20(K'j_0/3+4Ld)). $$

Use the following bounds with the row checker of saturated_mean.py.
The first row costs five, explicit rows end at 43, and the three
ordinary derivatives after removing the first monomial are bounded
by 1, 1 and 2.

| Order | Cap | Row allowance | Saving | L | J | K' |
|---|---:|---:|---:|---:|---:|---:|
| 4 | .84 | 1.07 | .32 | 2 | 20 | 15 |
| 5 | .80 | 1.03 | .33 | 2.1 | 19 | 24 |
| 6 through 40 | .77 | .99 | .33 | 2.1 | 16 | 28 |

The tail after order 40 has the original $.0002$ allowance
by ratio below $.55$. Adding this tail error in every row,
the worst high-order price $P_*$ is below $.939$.
For each $i$ the total Abel mass is at most $\lambda_i$,
but that attached to orders at least four is at most
$\lambda_i a_i^2$ by the two successive comparisons from degree
two. The unconditional squared-mean margin is therefore at least
$$ 1-2(AG+C\max(0,P_*-G)+B\phi)-BU^2>.036, $$
using $U,V$ at $v$. AM–GM finishes for positive deficit and
the first area identity gives the equality family at zero deficit.

Run python3 -B saturated_half.py for exact rational checks.
No Lean promotion.
