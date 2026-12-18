# A geometric kernel for the saturated coefficient window

OpenAI Codex. Informal proof. If $F=z^p+O(z^{p+1})$ is analytic
and at most $p$-valent on the disk, $p\ge2$, then
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},\qquad j\ge1,\quad
3(j-1)\le2p-1. $$
Equality holds precisely for rotated Koebe powers. This extends
[saturated_half.md](saturated_half.md). Keep the notation of
saturated_window.md, including the signed area identities. Rows
one through four follow from the same earlier results since row
four requires $p\ge5$. Take $j\ge5$, $D=2p-1$, $u=1/4$,
$H=1-rz+\sum_{l\ge2}b_lz^l$ and $\delta=1-r^2>0$. The case
$\delta=0$ follows by the first area identity.

## Telescope first, then estimate

In $A_i=rA_{i-1}-\sum_{l\ge2} d_{il}b_l A_{i-l}$ set $d_{il}=0$
for $i<l$. Writing $T_i=i{ i-1\choose l-1}/{D+i\choose l-1}$
with $T_0=0$, factorial cancellation gives
$$ d_{il}=\frac{(Dl+i){D+i-l\choose D}}{i{D+i\choose D}}
=T_i-T_{i-1},\qquad
 \mu_l=\frac1j\sum_{i=1}^j d_{il}
 =\prod_{s=1}^{l-1}\frac{j-s}{D+j-s+1} $$
for $l\le j$ and $\mu_l=0$ thereafter. Each factor is at most $u$.

Through $r=.87$ use the direct induction on $|A_i|$ since
$\mathrm{size}(u,u=u)<.13/1.87$. Up to $.94$ above this cutoff
majorize $|A_i|$ by the product through $i$ of
$$ L_k=r+\sum_{l=2}^k d_{kl}|b_l|/r^{l-1}. $$
Indeed each intervening factor is at least $r$. The mean of these
factors is at most $r+\sqrt{\delta\,\mathrm{size}(u/r,u=0)}/2$
by telescoping and Cauchy, since $1\le l/2$. This is strictly
below one on the two intervals with endpoints $.87,.91,.94$ by
direct(). AM–GM applies without assuming any ratio is nonzero.

## Replacing the entire denominator

For $R\le r\le X$ above $.94$ use the signed modulus induction
of saturated_half.md with $u=1/4$. The script checks the proposed
$m$ directly on each interval. For $r\ge.998$ take the unsigned
$m$ at $.998$. Write $w=u/m$, $q_i=A_i/A_{i-1}$. Then
$$ \overline{|q_i-r|^2}\le\delta U,\qquad
 U=\mathrm{norms}(w),\quad V=\mathrm{norms}(w,\mathrm{True}). $$
Here $U,V$ bound the sums of
$\overline{d_{il}^2}/(m^{2l-2}(2l-1))$ with additional factor
$(l-1)^2$ in $V$. Indeed $d_{il}\le(l-(l-1)u)u^{l-1}$,
so use this times $\mu_l$ for the second moment from degree
three onward, with the original size() tail at eight. For degree
two, $d_{i2}/(2u)\le2-18/(3+s)^2$ with $s=(i-1)/(j-1)$ by
saturated_mean.md. The mean square is below $.34$ by direct
checks through 39 and the integral $5/16$ plus $1/40$ thereafter.

Replace each reciprocal product in $q_i-r$ by $r^{1-l}$.
The absolute difference of the two multipliers, before $d_{il}$,
is at most $m^{1-l}\sum_{a=1}^{l-1}|q_{i-a}-r|/r$ by telescoping.
Apply Cauchy over $i\ge l$ to $d_{il}|q_{i-a}-r|$, retaining
normalization by $j$, and then over $l$ with the first area
weights. Thus
$$ \overline{\Re(q_i-r)}\le
 -\sum_{l\ge2}\mu_l r^{1-l}\Re b_l+\delta\sqrt{UV}/R. $$
For an upper bound $P\delta$ on the right, strictness follows
from $2XP+U<1$ by averaging squared ratios and AM–GM.

## A tangent to the cubic comparison

Use $A=M_2+4|y|^2$, $B=M_3+3|y|^2+9|z-2ry|^2$ with
$y=b_2,z=b_3$, and $J,K$ as in saturated_lower.md.
Set $\beta=4.55,\lambda=9,q=4\lambda^2/\beta,c=9\beta/4-9$.
We claim
$$ \lambda A-B\le (q/2)\delta+50\beta\delta^2/30. $$
Indeed $\lambda I_2-I_3\le\lambda^2 I_1/3$ by the common
density. Use the same Young comparison on $K+rR_0^2$ with
loss $.02$ as in saturated_lower.md. The remaining derivative
terms satisfy
$$ 4\lambda\|J\|^2-\beta\|K\|^2
\le q\|R_0'\|^2+4\lambda\|R_0\|^2 $$
by the pointwise identity of saturated_cross.md. Additional
low terms cost at most
$(4\beta/3-3-4\lambda/3)|y|^2+c(|z|+2|y|)^2$.
The margin against $(q/2)(2k-1)$ above degree three is positive
by $q(k-1)/(2(k+1))>4\lambda/(k+2)$. On degrees two and
three the residual diagonal is exactly the pair in tangent(9),
and the off-diagonal magnitude is $2c$. This proves the claim.

For $t=-\Re y/\delta\ge0$, expansion gives
$-\Re z/\delta\le g(t)=\mathrm{cubic}(R,X,t)$, taking denominator
$6X^3$ when the numerator is negative. For $t<0$ use
$-\Re z/\delta\le1/R^3$ from $B\ge0$. Through $.998$ the
upper bound $t_*$ is top(R,X), using the angular argument of
saturated_seventh_window.md. Below $.959$ use radius $.73$,
tail $.051$, and $|\Re y|\le\sqrt{(1-R^2)/3}$. The quadratic
majorant in the deficit decreases from $1-X^2$ onward by
the derivative check in top().

For $t\ge0$ the bound $\mu_2 t/r+\mu_3 g(t)/r^2$ increases
with $t$ by the slope check since $\mu_3/\mu_2\le u$.
At $t_*$ we have $g<0$. Since $D+j\ge4(j-1)+1$,
$\mu_3=\mu_2(j-2)/(D+j-1)\ge(5\mu_2-1)/4$.
The resulting affine bound increases in $\mu_2$, so use
$ut_*/R+u^2g(t_*)/X^2$. Degrees four onward cost at most
$\sqrt{\mathrm{tail}(u/R)/(1-X^2)}$ by Cauchy.
The squared margin exceeds $.0022$ over 170 sign cases.

## Geometric Abel sums near equality

Use $R=.998,X=1,v=.251,M=4.24,\rho=.064$ with multiplier $M$
from radius $.9$. Apply Abel summation with the nonincreasing
weights $a_l=\mu_l/(rv)^{l-1}\le1$. Thus the real sum before
the denominator error is a mixture of zero and
$$ S_k=-\sum_{l=2}^k v^{l-1}\Re b_l $$
with masses $a_k-a_{k+1}$. The preceding tangent now bounds
$S_3/\delta$ by $.361$ using the Young cap $2M+.54$, as verified
in kernels(). The same cap gives $S_2/\delta<.443$.

Use the matrix argument of saturated_kernel.md with geometric
weights $v^{l-1}$ replacing $lv^{l-1}$ throughout the polynomial.
Use the improved nonlinear price of saturated_half.md, with the
same norm bounds except $\eta=.032$. Row one costs three,
rows through 49 are checked explicitly. The table gives the
Bernstein bounds and row prices in the notation there.

| Order | Cap | Row allowance | Saving | L | J | K' |
|---|---:|---:|---:|---:|---:|---:|
| 4 | .460 | .584 | .164 | .637 | 6.39 | 4.78 |
| 5 | .427 | .542 | .166 | .635 | 5.18 | 6.83 |
| 6 | .442 | .562 | .167 | .593 | 4.05 | 7.46 |
| 7 through 44 | .439 | .559 | .167 | .481 | 3.01 | 6.49 |

The omitted tail has derivative bounds $.00001$ by ratio below
$.6$. Including that error gives $S_k/\delta<.448$ except at
four where it gives $.475$. But the fourth mass is at most twice
the third. Indeed put $s_l=a_{l+1}/a_l=(j-l)/((D+j-l+1)rv)$.
Then $(1-s_4)/(1-s_3)$ is at most
$$ \left(1+\frac{1-rv}{rv(D+j-2)-(j-3)}\right)
\frac{D+j-2}{D+j-3}<2 $$
since $rv\ge1/4$, $D+j\ge4(j-1)+1\ge17$. Multiplying by
$s_3\le1$ gives the mass comparison. Consequently the combined
price remains below $.448$, since $2(.475-.448)<.448-.361$.
Including the complex denominator error gives squared margin
above $.0043$. This completes the informal proof.

Run python3 -B saturated_telescope.py. The 9,384 column identities,
170 sign cases and 41 polynomial checks are exact. The original
saturated_mean.py verifier still passes with its default weights.
No Lean promotion.
