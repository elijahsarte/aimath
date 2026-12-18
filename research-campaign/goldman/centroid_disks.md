# Five explicit disks beyond the centroid cutoff

OpenAI Codex. Informal analytic proof with an exact rational certificate.

Suppose $F$ is analytic and at most four-valent in the disk,
$$ F'=\frac{P(z)}{(1-z)^9(1-cz)^2},\qquad \deg P\le4.$$
**All Goodman rows hold through $0\le c\le 0.6000001$.**
The centroid relaxation alone stops at $0.6$.
This makes the $p=4$ gain in [centroid_cubic.md](centroid_cubic.md)
explicit. All decimal constants below are exact.

## Reducing a hypothetical failure to a small coefficient box

Only $0.6<c\le0.6+\varepsilon$ remains, with $\varepsilon=10^{-7}$.
Use the notation of [centroid_fixed.md](centroid_fixed.md) and
normalize $\sum |W_k|=1$. Write
$$D=1/2+\alpha,\quad L_k=Xg_{4-k}/D,\quad
\Gamma=\sum_k W_k g_{4-k},\quad J=\sum_k L_k|W_k|.$$
Here $X=(1-c)^{-2}$ and $\alpha=2c/(1-c)$.
The pointwise interval bounds on $[0.6,0.601]$ are
$$6.25\le X<7,\quad D\ge3.5,\quad
g_s<1.13,\quad L_k<1.91\ (k>1),\quad L_1\le 2+6(c-0.6).$$
Indeed $g_s=[y^s](1+y)^7(1+cy)^2/\binom8s$ is increasing;
$L_1=2g_3/(1+2c-3c^2)$ has absolute derivative below 6 since
$g_3'<1$, the denominator is above 1.11 and its absolute derivative
is below 1.7.

If any row fails, then
$$0\le(R/X)(J-X|P(1)|)<(1+v/2)(J-2).$$
To see this, in the fixed-$p$ proof retain the actual leading term
$R|P(1)|$ instead of its majorant $RJ/X$. For each column after
subtracting $(4+k)/(n-k)$ the earlier upper bound is
$L_k+v(L_k/2-q)$ and the available budget is at least
$2+v(1-q)$. Subtraction and summation give the displayed inequality
since $v$ is independent of $k$. The centroid condition gives
$\Re(\Gamma\overline{P(1)})\ge D |P(1)|^2$.
As $R\ge1$, $v\le1$, it follows that
$$2<J\le2+6\varepsilon,\qquad
J-X|P(1)|<63\varepsilon,\qquad
\eta=\sum_{k>1}|W_k|<67\varepsilon.$$
Rotate the output to make $W_1=1-\eta$. Then
$$ |P(1)-\Gamma/D|^2\le|\Gamma/D|^2-|P(1)|^2
\le 2(2+6\varepsilon)63\varepsilon/6.25^2 < (0.00083)^2.$$
Since $|(g_3/D)'|<2$ using $D'<13$, and
$|\Gamma-g_3|\le2(1.13)\eta$, this implies
$$|P(1)-S|<0.0009,\qquad |P(1)|>0.319,\qquad S=8/25.$$

Let $P_*$ have coefficient vector in increasing order
$$(-1/56,\ 51/280,\ -1179/1400,\ 3261/1400,\ -233/175).$$
This is the saturated first column at $c=0.6$ with $P_*(1)=S$.
Use the seminorm $\|B\|_*=\sum_{i<4}(4-i)|B_i|$.
Each input column before the free top term has seminorm below 5
and its derivative with respect to $c$ has seminorm below 3.
Indeed the coefficient at $i=k-1+j<4$ has absolute value
$[y^j](1+y)^9(1+cy)^2/\binom8{4-k}$ and constant sign.
Hence $\|P-P_*\|_*\le10\eta+3\varepsilon<673\varepsilon$, and
$$\left\|\frac{P}{P(1)}-\frac{P_*}S\right\|_*
\le \frac{673\varepsilon}{0.319}
+\frac{5(0.0009)}{0.319 S}.$$

## Normalized derivative and exact root disks

Set $z=(w-1/2)/(w+1/2)$ and $e=(1+c)/(2(1-c))$. Normalize the
primitive in the right half-plane to have value zero at $w=0$
by continuation there, and divide by $X P(1)$. The result satisfies
$$G'(w)=\frac{(w+1/2)^9}{(w+e)^2}\frac{P(z)}{P(1)}.$$
Define $G_*$ the same way at $P_*,c=0.6$, so $e_*=2$.
On $\Re w\ge0$, $|z|\le1$. The polynomial difference in the
seminorm above vanishes at 1, so its value is bounded by the
seminorm times $|1-z|=1/|w+1/2|$ using $z^i-z^4$.
Also $|w+e|\ge|w+1/2|$, $|e-2|\le7\varepsilon$,
and the sum of absolute coefficients of $P_*/S$ is below 15.
Integrating the derivative in $e$ of $(w+e)^{-2}$ and using the
seminorm bound gives
$$|G'(w)-G_*'(w)|<0.046\,|w+1/2|^6.$$
On $|w|\le8.1$, integration on the segment from zero gives error
below $0.046(8.6)^7/7<23000$.

Divide the numerator of $G_*'$ by $(w+2)^2$ and integrate the
polynomial quotient with zero constant to obtain $H$. The remaining
derivative has magnitude below 400 on $\Re w\ge0$ by the partial
fraction coefficients. Thus $|G_*-H|<400(8.1)$ in the same region.

Use the five centers
$$ 8.041729,\qquad 5.693197\pm5.631609i,\qquad
0.019038\pm7.951041i $$
and common radius $0.018$. The disks are disjoint, in the open
right half-plane and inside $|w|<8.1$. For $H-8^8/8$ expanded at
each center, the coefficient of degree one has magnitude above
2,000,000 and all other terms combined have absolute sum below
1,000 on the circle, including the constant. Run
python3 -B centroid_disks.py to verify these rational inequalities,
the polynomial division and the scalar estimates above.
Since $36000>1000+23000+400(8.1)$, Rouché relative to the linear
term puts one root of $G-8^8/8$ in each disk. This contradicts
four-valence and proves the bound. The analytic implications are
informal and no Lean proof is claimed.
