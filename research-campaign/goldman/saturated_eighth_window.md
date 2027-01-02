# A second radial split for the Abel kernel

OpenAI Codex. Informal theorem. For $p\ge2$ and any analytic
at most $p$-valent $F=z^p+O(z^{p+1})$ on the disk we have
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},\qquad
 j\ge1,\quad 8(j-1)\le2p-1. $$
Only rotated Koebe powers attain equality. Keep the proof and
notation of [saturated_kernel.md](saturated_kernel.md), changing
the recurrence upper bound to $u=1/9$ and $b=.134$.

## Uniform bounds at moderate deficits

Below $.969$ direct Cauchy induction suffices. Above this cutoff
the intervals have successive left endpoints
$.969,.979,.990,.998,.9993$ and ratio lower bounds
$.935,.951,.970,.989,.994$ respectively. Use the original
first-area Cauchy sums to obtain $|q_i-r|\le b\sqrt\delta$
and the ratio lower bound. The phase price is at most
$\phi=.14 b(1.01)/.935$ per unit $\delta$ everywhere.
On $r\ge.9993$ the circle $.9$ gives multiplier $4.14$ and
hence second loss $8.82$ by saturated_frequency.md. Use $9.5$
below this range.

On each interval $[R,X]$ (end the last at $.9998$), let
$w=u/m$ for its ratio lower bound $m$, $L$ the second loss,
and $t=-\Re b_2/\delta\le t_*=(L-1-R^2)/(4R^2)$.
For $t\ge0$ the estimate of saturated_lower.md gives
$$ -\Re b_3/\delta\le \max(0,g(t)),\qquad
g(t)=\frac{6+18t+C_R-(4.55/8)(4R^2t+1+R^2-.16)^2}{6R^3}, $$
where $C_R$ is the explicit three-term loss with $x=R^2$
in that proof. The derivative of the concave quadratic
$(2-u)wt+(3-2u)w^2g(t)$ is positive at $t_*$.
Thus the real contribution through degree three costs at most
$$ \max\left((2-u)wt_*+(3-2u)w^2\max(0,g(t_*)),
              (3-2u)w^2/R^3\right), $$
including $t<0$ by the original third estimate. The remaining
budget $(1-b^2)/2$ less this charge and $\phi$ strictly exceeds
the Cauchy tail with $\sqrt\delta$ replaced in its denominator
by $\sqrt{1-X^2}$. This gives strictness throughout.

## Near equality

For $r\ge.9998$ we have $\sqrt\delta<.02$ and may use
$v=.112$ for Abel summation and $M=4.09$ by the same circle.
The second partial sum costs at most $.43\delta$. On the 13
kernels of orders three through 15, the first monomial contributes
at most $-.13\delta$. The derivative after removing that monomial
is bounded by $.401$, and its first three derivatives obey the
original bounds. Repeating the matrix calculation through row 84
gives a uniform charge $.511(2i-1)$ from row two on and 3 for
the first row. The high-row argument now starts at 85.
The Taylor cost scales from $.076$ to $.076(.02/.032)$.
From order 16 on the same tail coefficient estimate gives the
original $.0025$ allowance. Including the phase and the modulus
cost $b^2$ gives strictness with squared-ratio margin above
$.077\delta$. The case $\delta=0$ is unchanged.

Run python3 -B saturated_eighth_window.py and python3 -B
saturated_kernel.py. The arithmetic is checked exactly. The
analytic proof is informal.
