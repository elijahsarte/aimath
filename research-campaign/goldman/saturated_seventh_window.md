# A partial Hardy saving and radial kernel derivatives

OpenAI Codex. Informal proof. For every analytic at most $p$-valent
$F=z^p+O(z^{p+1})$ on the disk with $p\ge2$,
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},
 \qquad j\ge1,\quad 7(j-1)\le2p-1. $$
Only rotated Koebe powers attain equality. Keep the notation of
[saturated_eighth_window.md](saturated_eighth_window.md). Here
$u=1/8$ and $b=.151$. As in that argument, the absolute induction
covers $r\le.963$. We tighten two different estimates above it.

## A lower cost when the quadratic term is large

For $.963\le R\le r\le X\le .998$ put $D=1-X^2$, $t_0=1.57$.
Suppose $t=-\Re b_2/\delta\ge t_0$. Let $a=.8$, $A=.103$.
In the angular argument of saturated_radius.md use
$Y=(9.5-1-R^2)(1-R^2)/(4R^2)$ to bound $|\Re b_2|$.
The numerical condition there now reads
$a^4(1+2(2+a)^2/B)<8L$, using lower bounds for $B,L$
as in the script. For $T=\Im b_2$, $|z|=a$, this gives
$$ |H(z)|\le1+ra-a^2t_0\delta+4T^2+
  \sqrt{A(\delta-3T^2-3t_0^2\delta^2)}. $$
Using $\sqrt{Ax}\le(4/3)x+3A/16$ and $r\le1-\delta/2$,
we get the upper bound
$$ h=1+a+(4/3-a/2-a^2t_0)D-4t_0^2D^2+3A/16. $$
The coefficient of $D$ is negative. Let $M_0$ be $h^2/a$
rounded up to a multiple of $.001$. Then $|H|^2\le M_0$ and
$I_2\le 2M_0 I_1$ as in saturated_second.md.

Use the multiplier algorithm of saturated_frequency.md with
$C=2M_0+.54$ in place of $9.5$ and $M_0$ in place of $4.5$.
Work down through $k=3$ only, then set $\alpha_2=\alpha_3$,
since the Young comparison is needed only from degree two
onward. Write $\alpha=\alpha_3$, $a_3=2/9$ and
$d_3=\alpha a_3/(\alpha-a_3)$. In the price of $|b_2|^2$
this leaves a signed difference
$$ S_0=3C-4d_3-4-16(M_0-1)\alpha. $$

In the weighted Hardy inequality retain the slack from the
partial sum of degrees one and two of $HR_0'$, where
$R_0=H-1+rz$. It is at least $S_1|b_2|^2$ after the factor four,
with
$$ S_1=4(\alpha-\alpha_4)(4M_0-8-4/(M_0-1)). $$
Indeed the two output coefficients are $2b_2,3b_3-2rb_2$.
Subtract their squared moduli from $M_0(4|b_2|^2+9|b_3|^2)$
and minimize the resulting lower quadratic in $|b_3|$ using
$r\le1$.

The degree-two Young comparison leaves an additional square
$$ 4(\alpha-a_3)
  |3b_3+(a_3/(\alpha-a_3)-2)rb_2|^2. $$
Bound $|b_3|/|b_2|$ by
$Z=\sqrt{(1/(Dt_0^2)-3)/5}$ using the first area estimate.
Thus $S_2|b_2|^2$ can be saved with
$$ S_2=4(\alpha-a_3)
  \max(0,(a_3/(\alpha-a_3)-2)R-3Z)^2. $$
These two savings arise in separate inequalities. Consequently
$S=S_0+S_1+S_2>0$ and
$$ (1+r^2+4r^2t)\delta\le C\delta-S|b_2|^2. $$
Even without the assumption $t\ge t_0$ this proves
$$ t\le\max\{t_0,(C-1-R^2-SDt_0^2)/(4R^2)\}. $$

Apply the direct cubic comparison of saturated_eighth_window.md
using this upper bound on each interval $[R,X]$ of length $.001$
between $.963$ and $.998$, with $m=R-b\sqrt{1-R^2}$ rounded
down by using the next millionth for the square root. The
squared-ratio margin exceeds $.009\delta$ on all 35 intervals.

## Sharper nonlinear estimates near equality

For $.998\le r<1$, take $\rho=.064$, $v=.127$,
$M=4.25$ as allowed by the same radius $.9$ argument.
The Abel coefficients now have total mass at most
$1-u/2$ since $c_2\le(2-u)u/m$ and $v\ge u/m$.
Check orders three through 17 of saturated_kernel.md with
first monomial contribution at most $-.151\delta$,
derivative bound $.461$ after its removal and matrix allowance
$.59(2i-1)$ above row one. The first row costs at most three.
The explicit calculation goes through row 114 and the uniform
tail estimate starts at 115. The omitted series starts at
order 18 with the original derivative allowances $.0002$.

For nonlinear terms use $x=|P+tR|^2$ in the notation of
saturated_kernel.md (here $R=H-P$). The absolute third derivative
of $G(x)$ divided by $|R|^3$ is
$$ |4\sqrt x\cos\theta
      (3G''(x)+2x\cos^2\theta G'''(x))|, $$
with $\theta$ the angle between $P+tR$ and $R$. Drop the leading
cosine and bound the affine factor at $\cos^2\theta=0,1$.
Bernstein coefficients of the squared polynomials give bounds
4 for $G=f$ and 3 for $G=A=f'$. The second derivative of $A$
in the parameter, divided by $|R|^2$, is bounded by $.9$ using
$2|A'+2x\cos^2\theta A''|$ in the same way. The identities extend
by continuity at $x=0$.

With $\eta=.032$ and the original norm constants except $.44$
for the Hardy norm of $R^2/\delta$, the combined price before
the Abel mass factor is below $.487\delta$, including the direct
second partial sum. After the mass factor and phase charge the
margin in the squared ratio exceeds $.021\delta$. This proves
strictness. Zero deficit gives the equality family as before.

Run python3 -B saturated_seventh_window.py. Its bounds are exact
rational comparisons. The analytic proof is informal.
