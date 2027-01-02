# Recovering a Hardy prefix in the geometric kernel

OpenAI Codex. Informal proof extending saturated_telescope.md. For
analytic at most $p$-valent $F=z^p+O(z^{p+1})$ on the disk, $p\ge2$,
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},\qquad j\ge1,\quad
 23(j-1)\le8(2p-1). $$
Only rotated Koebe powers attain equality. Use the same initial
rows, now with $p\ge5$ at row four, and the same zero-deficit
argument. Put $u=8/31$, $n=j-1\ge4$, $D=2p-1$.

## Through radius .997

Use direct induction up to $.85$ and the product majorant on
$[.85,.90],[.90,.94]$. To check $B=.34$, average the square of
$$ \frac{1-(1+8s/23)^{-2}}{2u},\qquad s=(i-1)/n, $$
through $n=38$, then use the upper integral sum at 1000 points
plus $1/40$. All the telescoping and complex product replacement
bounds are unchanged. In the tangent argument take $\lambda=9$
below $.99$, then 10. For $a=\mu_2$ use
$$ \mu_3=a\frac{a-1/(D+j)}{1-1/(D+j)}\ge (1+u)a-u $$
since $1/(D+j)\le1-a/u$. Hence test the slope with $1+u$ in
place of $5/4$. The squared margin exceeds $.0043$ across the
150 sign cases of direct().

## Refining the radial matrix

Above $R=.997$ set $v=.259,\rho=.078,M=4.26$ and use the
geometric sums of saturated_telescope.md. Take $\eta=.039$ and
increase the disk norm price for the squared remainder from
$.20$ to $.21$, keeping the other constants. Use $\lambda=10$
for order three. The tail after order 48 has the same $.00001$
allowance by ratio below $.6$.

For $W=H-(1-z)$ the matrix calculation charges the entire term
$2\int A(|H|^2)|W'|^2$ at $2C\|W'\|^2$, where $A$ is the derivative
with the first monomial removed and $C$ its cap on $[0,M]$.
Certify the stronger line
$$ A(x)+s(M-x)\le C $$
by Bernstein coefficients. This saves
$2s(M\|W'\|^2-\|HW'\|^2)$ in normalized disk norms.
Write those norms as Hardy prefix sums with weights
$1/k-1/(k+1)$ on the first $k$ coefficients. Each difference
is nonnegative since multiplying the truncated input by $H$
preserves the corresponding output prefix and costs at most
$M$ in squared Hardy norm. With $e=1-r$ the prefix at $k=2$
alone gives a saving of at least
$$ \frac{2s}6 \left[(M-1)e^2+4M|b_2|^2-|2b_2-re|^2\right]
 \ge\frac{8s}6(M-3/2)|b_2|^2 $$
by $|2b_2-re|^2\le6|b_2|^2+3e^2$. Subtract precisely this
diagonal term before the row test. Use first row three, explicit
rows through 51 and the table below.

| Order | C | s | Row | Saving from first monomial | L | J | K' |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4 | .478 | .026 | .575 | .171 | .702 | 7.26 | 5.36 |
| 5 | .442 | 0 | .562 | .173 | .744 | 6.21 | 8.02 |
| 6 | .456 | .031 | .542 | .174 | .710 | 4.95 | 9.14 |
| 7 | .449 | .023 | .543 | .174 | .586 | 3.84 | 8.18 |
| 8 | .452 | .035 | .533 | .174 | .445 | 2.81 | 7.37 |
| 9 | .451 | .032 | .535 | .174 | .353 | 2.04 | 5.96 |
| 10 through 48 | .451 | .034 | .532 | .174 | .319 | 1.92 | 4.85 |

## Bounding all exceptional Abel masses at once

The resulting prices $P_k$ for $S_k/\delta$ from order two
through eight are $.461,.365,.482,.471,.446,.435,.412$.
The last also applies at every higher order. Consequently with
$a_l=\mu_l/(rv)^{l-1}$ the combined price is at most
$$ P_2a_2+\sum_{l=3}^8(P_l-P_{l-1})a_l. $$
Put $x=1/n$, $b=\mu_2\in[0,u/(1+ux)]$. Each successive
multiplier in $a_l$ is
$$ \frac{b\max(0,1-kx)}{rv(1-kxb)},\qquad 0\le k\le l-2. $$
It increases in $b$ and decreases in $x,r$. Check $4\le n<100$
separately and cover the rest by $0\le x\le.01$, $0\le b\le u$.
Bisect only the interval for $b$, using upper or lower products
according to the sign of each difference. The 574 resulting
boxes give a price below $.4432$. The allowed price after the
complex denominator error exceeds $.446$, giving strictness
by the same squared-mean argument.

Run python3 -B saturated_prefix.py. Exact rational arithmetic
covers the sign intervals, boxes and kernel checks. No Lean promotion.
