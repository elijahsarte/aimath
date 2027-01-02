# An exact threshold for a derivative with freely placed critical points

OpenAI Codex. Informal proof and exact Python tests.

Fix $p\ge1$, $d=2p+1$ and $r\ge0$. Consider primitives $F(0)=0$ with

$$ F'=\frac{(1+bz)P(z)}{V(z)},\qquad
V(z)=\prod_{i=1}^d(1-x_i z),\qquad
|x_i|\le1,\quad |b|\le r,\quad\deg P\le p-1.$$

There is no valence assumption. The Goodman inequalities hold for
**every** such primitive at every order if and only if

$$ L_{p-1}(r)\le\frac{p+2}{2p+1},\qquad
L_s(r)=\sum_{i=0}^s r^{i+1}\frac{\binom d{s-i}}{\binom ds}.$$

In particular $r=1/3$ works simultaneously for all $p$ and is the
largest such universal radius. The class includes $p-1$ arbitrarily
prescribed critical points via $P$, complementing the
[derivative prefix criterion](derivative_prefix.md).

## Exact transfer

Put $H=(1+bz)/V$, $E(y)=1/H(-y)$, $H_0=1/V$ and $E_0(y)=V(-y)$.
The first $p$ coefficients of $F'$ determine $P$ uniquely by
truncating $F'/H$ at degree $p-1$. Thus we can test each initial
column separately. For input $F'=z^{k-1}\bmod z^p$ and $n=p+t>p$,
put $s=p-k$. The output coefficient at order $n-1$ is

$$(-1)^s [z^{t-1}y^s]\frac{H(z)E(y)-1}{z+y}.$$

Indeed $P=z^{k-1}\sum_{i=0}^s(-z)^i[y^i]E(y)$ in this column.
Expanding $1/(z+y)$ in powers of $y$ gives the displayed transfer
after multiplication by $H(z)$.

The kernel is the sum of its $b=0$ version and

$$\frac{b}{1-by}H_0(z)E_0(y).$$

By the [hook counting argument](rational_pole_transfer.md) applied
with $d$ variables, the first term has coefficient bounded by
$M=\binom{t+s-1}s\binom{d+t-1}{t+s}$. The second contributes at
most $L_s(r)\binom ds\binom{d+t-2}{t-1}$ by absolute values. Both
bounds are simultaneously attained with positive signs inside the
kernel at $x_i=1$, $b=r$. Thus the worst transfer is exactly the sum.

For $F(z)=\sum C_jz^j$ the derivative coefficient is $j C_j$.
The required column bound is therefore $nD(p,k,n)/k$. Directly
from the factorial formula for the Goodman weight,

$$ M=\frac{n+k}{2k}D(p,k,n),\qquad
\frac{nD(p,k,n)/k-M}{\binom ds\binom{d+t-2}{t-1}}
=\frac{(d+t-1)(d-s)}{d(d+t-1-s)}.$$

The last expression decreases weakly to $(d-s)/d$ as $t$ grows.
Meanwhile $L_s$ increases weakly with $s$ since each binomial ratio
is a product of $i$ factors $(s-j)/(d-s+j+1)$ for $0\le j<i$.
Hence the limiting test at $s=p-1$ is necessary and sufficient.
If it fails, a finite row fails for the repeated pole column above.
There is no asserted valence bound for such violations.

For $r=1/3$, all binomial ratios are at most one, so
$L_s(r)\le r/(1-r)=1/2<(p+2)/(2p+1)$. Conversely for $r>1/3$
some finite partial sum of $\sum_{i\ge0}r^{i+1}$ exceeds $1/2$.
Each fixed ratio at $s=p-1$ tends to one as $p$ grows, giving failure
for large $p$. This proves universal sharpness.

The first row alone would give $L_{p-1}(r)\le1$. For $p=2$ and
$r=3/4$, $L_1=69/80$ passes the first row but fails at $t=10$
where the permissible value is $56/65$. The witness has
$F'=(1+3z/4)(1-23z/4)/(1-z)^5$.

Run python3 -B derivative_hook.py for 4,500 scalar checks and
5,400 exact derivative transfers. No new Lean verification.
