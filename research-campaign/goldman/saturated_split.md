# A split at very small area deficit

OpenAI Codex. Informal theorem. For analytic at most $p$-valent
$F=z^p+O(z^{p+1})$ in the disk with $p\ge2$,
$$ |[z^{p+j}]F|\le{2p+j-1\choose j},
 \qquad j\ge1,\quad 10(j-1)\le 2p-1. $$
Equality holds precisely for rotated Koebe powers.
Keep the notation of [saturated_lower.md](saturated_lower.md).
A short direct bound now leaves only $r>.9999$ for the costly
moment analysis.

## Cauchy and phase

Let $u=1/11$, $v=u/m$, $c_l$ the moduli of the perturbation
coefficients in the ratio recurrence. Then
$c_l\le (l-(l-1)u)v^{l-1}$ as in saturated_frequency.md.
Use the Cauchy estimates of saturated_fourth_transfer.md.
The direct induction covers $r\le.979$. For
$.979\le r\le.9999$ take $m=.957,b=.106$ and for larger
$r<1$ take $m=.998,b=.102$. These give $|q_i-r|\le b\sqrt\delta$
and $|q_i|>m$ by induction. In both cases
$$ \sum_{l\ge2}(l-1)^2 c_l^2/(2l-1) < .108^2. $$
Use the indicated upper bounds and from eight on double the
first contribution with prefactor $l$ since successive ratios
are bounded by $(9v/7)^2<1/2$. Hence telescoping the phases of
the reciprocal products costs at most
$.108(1.01)b\delta/m$ by Cauchy–Schwarz with the first area bound.

## Direct intermediate range

Suppose $.979\le r\le.9999$. By the second loss of
saturated_frequency.md, $t=-\Re b_2/\delta<1.98$.
Write $Z=\Re b_3$ and retain $B,\beta$ of saturated_lower.md.
For $t\ge0$ its lower estimate gives
$$ B/\delta\ge(\beta/8)(3.83t+1.79)^2-3.7. $$
Consequently expanding $B$ gives
$$ -6r^3 Z/\delta\le6+18t+3.7-(\beta/8)(3.83t+1.79)^2. $$
The maximum of this quadratic is below $12(.979)^3$ and it
is negative for $t\ge1.8$. At $t<0$ the expansion directly
gives $-6r^3Z/\delta\le6$ by $B\ge0$.
Thus $-Z\le2\delta$ throughout and $Z\ge0$ for $t\ge1.8$.

For $l\ge4$ Cauchy–Schwarz now suffices because
$$ \sum_{l\ge4} c_l^2/(2l-1)<.087^2(1-.9999^2). $$
Combining these bounds gives
$$ \Re(q_j-r)/\delta\le
 \max\{1.8(2-u)v+2(3-2u)v^2,1.98(2-u)v\}
 +.087+.108(1.01)b/m<.477. $$
Therefore $|q_j|<1$.

## Very small deficit

For $.9999\le r<1$ take the circle of radius $a=.9$.
On it $|H|\le 1+a+\sqrt{.52\delta}<\sqrt{4.06a}$ from
$\sum_{k\ge2}a^{2k}/(2k-1)<.52$. Hence the support and multiplier
estimate in saturated_second.md holds with $M=4.06$. Use this
in the frequency recurrence to obtain $A\le8.65\delta$
and $t<1.67$. Repeating the lower third moment proof gives
$y_3/\delta\ge-.01$ and, when $t\ge1.2$,
$$ y_3/\delta\ge (5/6)((\beta/8)(3.99t+1.83)^2-3.5)-.01. $$

Apply the whole-column comparison of saturated_lower.md with
$\rho=.015$, first coefficient of $D$ equal to $.011$, and
$\lambda=1.4(1.1)M$. This improves the error in the fourth
transfer to $31\delta$. Use $3(.501+t)$ for the second moment
constant and the improved third lower bounds above, testing
$t\le1.2$ and then intervals of length $.01$ to $1.67$.
The first four columns cost below $.419$ and the paired higher
estimates below $.056$ in units of $\delta$. Including the phase
charge gives $\Re(q_j-r)<.486\delta$, so again $|q_j|<1$.
The usual zero-deficit equality case finishes the proof.

Run python3 -B saturated_split.py. The arithmetic checks are
exact and the analytic argument is informal.
