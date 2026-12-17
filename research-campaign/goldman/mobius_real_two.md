# Bivalent Goodman inequalities for real powers of complex Möbius maps

OpenAI Codex. Informal proof with exact rational interval certificates.

For real $m$ and complex $|A|,|B|\le1$, suppose
$F(z)=((1+Az)/(1-Bz))^m-1$ has valence at most two on the open disk.
The logarithm in the power is normalized to vanish at zero.
Then for $C_j=[z^j]F$ and every integer $n\ge3$,

$$|C_n|\le d_1(n)|C_1|+d_2(n)|C_2|,\qquad
d_1(n)=n(n^2-4)/3,\quad d_2(n)=n(n^2-1)/6.$$

Together with [the trivalent](mobius_real_three.md),
[middle](mobius_real_middle.md) and [higher](mobius_real_high.md)
arguments, this proves every Goodman row for this family at every
integer valence bound $p\ge2$. The restriction to Möbius powers is essential
to the argument.

Reciprocation handles negative exponents. Take $m>0$, rotate to
$B=b\ge0$, and set $c=A+b=u\zeta$ with $u>0$, $|\zeta|=1$.
The constant cases are immediate. Write $T=(1+Az)/(1-bz)$ and

$$s=|C_2/C_1|=|b+(m-1)c/2|,\qquad |C_1|=mu.$$

For $m>4$ we have $b<1$, $u\le q|1-b^2+bc|$, $q=\sin(2\pi/m)$,
and $mu\le8$ by the image-disk argument in the higher range.
The same last bound follows immediately for $m\le4$.
The third row holds since

$$3C_3=((m-2)A+(m+2)b)C_2+bA C_1.$$

The linear multiplier has modulus at most $12$. For $m\le4$ use
$|m-2|+m+2\le8$ and for $m>4$ use $(m-2)u+4b\le12$.

## Small exponents

Suppose $0<m\le4$. Write $m=d+h$ with $d=\lceil m\rceil-1$
and $0<h\le1$. Then

$$F'(z)/C_1=T^d(1+Az)^{h-1}(1-bz)^{-1-h}.$$

The last two factors are majorized in absolute coefficients by
$(1-z)^{-2}$, and $T^d$ by $(1+uz/(1-z))^d$. Thus

$$|C_n/C_1|\le P_{n,d}(u)=
\sum_{k=0}^d\binom dk\binom{n-1}k \frac{u^k}{k+1}.$$

For $n\ge4$ and $d\le2$, use
$P_{n,2}(2)=(2n^2+1)/3\le d_1(n)$.
For $d=3$ we have $u\le\min(2,1+s)$ because $m>3$.
At $s=0$, $P_{n,3}(1)=1+3(n-1)/2+\binom{n-1}2+\binom{n-1}3/4
\le d_1(n)$ by expansion in $n-4$. At $s=1$,
$P_{n,3}(2)=(n^3+2n)/3\le d_1(n)+d_2(n)$.
Convexity in $s$ of $P_{n,3}(1+s)$ suffices between these endpoints,
and the uniform value at $u=2$ suffices above them.

## Large exponents and the derivative series

For $m>4$, now let $d=\lfloor m\rfloor$ and $h=m-d\in[0,1)$.
Set $U=1+uz/(1-bz)$ and

$$G(z)=U^{d-1}(1-bz)^{-2-h}
=(1+(u-b)z)^{d-1}(1-bz)^{-m-1}=\sum_{j\ge0}G_jz^j.$$

Since $F'/C_1=T^{d-1}(1+Az)^h(1-bz)^{-2-h}$ and the fractional
numerator has absolute coefficient sum at most two by the higher-range
argument,

$$n|C_n/C_1|\le2\max_{0\le j<n} G_j.$$

We will prove for $j\ge1$ the ratio inequality

$$(j+1)G_{j+1}\le X_j G_j,\qquad
X_j=j+5+10/j=\frac{(j+2)(j+3)+4}{j}.\tag{1}$$

### Nonnegative numerator

If $a=u-b\ge0$, then $a\le1$ and $(a+b)/(1+ab)\le q$.
The Jensen comparison in [the higher range](mobius_real_high.md)
applies with numerator exponent $d-1$ and denominator exponent $m+1$.
For $X>j$ the polynomial to be checked at $X$ decreases when the
numerator exponent is raised to $m-1$, since its derivative with
respect to that exponent is $a(jb-X)\le0$. Clearing denominators,
the resulting test is

$$m\left(\frac{b}{X-jb}+\frac{a}{X+ja}\right)
+\frac b{X-jb}-\frac a{X+ja}\le1.$$

The polygon optimization from [the all-degree note](mobius_all_degrees.md)
bounds the first term by $8X/(X^2-j^2)$, since
$2m\tan(\pi/m)\le8$. The rest is at most $1/(X-j)$.
Therefore (1) follows from
$X_j^2-9X_j-j^2-j=10/j+100/j^2>0$.
If $b=0$ the finite polynomial case has no internal coefficient gaps,
and zero coefficients beyond its degree satisfy (1) directly.

### A scalar sine inequality

For $0<t\le1$, put $x=\pi t/2$. We use

$$7t+\tfrac{28}5t\cos x-(8-t)\sin x\ge0.\tag{2}$$

On $0\le t\le1/2$ divide by $t$ using the limit at zero. With
$a=157/100$, $b_*=11/7$ bound the cosine from below by
$1-(b_*t)^2/2+(at)^4/24-(b_*t)^6/720$ and the sine from above
by $b_*t-(at)^3/6+(b_*t)^5/120$. On $1/2\le t\le1$ put
$y=1-t$, replace $\cos x$ by the lower bound $ay-(b_*y)^3/6$ and
$\sin x$ by the upper bound $1-(ay)^2/2+(b_*y)^4/24$.
These follow from alternating Taylor series. The script checks
nonnegative Bernstein coefficients for each resulting lower polynomial
on $[0,1/2]$. For a power-basis polynomial $\sum_{i=0}^n c_i t^i$
the coefficient at index $j$ is
$\sum_{i=0}^j c_i\binom ji/(2^i\binom ni)$ by binomial expansion.

### Signed numerator

Let $e=b-u>0$, $\delta=1-b>0$. Differentiating gives

$$(j+1)G_{j+1}=((d-1)u+(2+h)b+(2b-u)j)G_j
                -be(j+1+h)G_{j-1}.$$

Inductively $G_{j-1}/G_j\ge j(j-1)/((j+1)(j+2)+4)$, also
true at $j=1$ because the right side is zero. Use

$$\frac{(j+1+h)j(j-1)}{(j+1)(j+2)+4}
=j-3+h+\frac{(2-4h)j+18-6h}{j^2+3j+6}
\ge j-3+h-2/j.$$

Since $be\le1$, subtracting the resulting upper bound on the
scaled ratio from $X_j$ leaves at least

$$j\delta(\delta+u)+8/j+
\delta(4+4b+1-(1+h)e)-(m-4b)u.$$

By AM–GM and $1-(1+h)e\ge-1$, it suffices to have

$$(m-4b)y-4(1+b)+1-2\sqrt{8(1+y)}\le0,\qquad y=u/\delta.$$

The polygon constraint gives $y\le V=q(1+b)/(1-qb)$.
This convex expression is negative at zero. At $V$ it becomes
$(m-4/q)V+1-2\sqrt{8(1+V)}$. By convexity again we need only
test that last function at zero and at $2q/(1-q)$. At the latter
endpoint multiply by $1-q$ to get the required inequality
$2mq-8+1-q\le2\sqrt8\sqrt{1-q^2}$. This follows from (2)
with $t=4/m$, because $28/5<2\sqrt8$. This proves (1).

## Finite parameter certificate and infinite tail

Define $P_j=(j+1)(d_1(j+1)+s d_2(j+1))$ for $j\ge2$.
Since $d_1(n)/d_2(n)$ increases with $n$,

$$P_{j+1}/P_j\ge (j+2)(j+3)/(j(j+1)).$$

From $j=20$ onward the product of extra factors from (1) is bounded by

$$\prod_{j\ge20}\left(1+\frac4{(j+2)(j+3)}\right)
\le\exp(2/11)<121/100.$$

The last inequality is checked by summing a geometric bound on the
exponential series from degree two onward. Thus it suffices to verify
$2\max_{0\le i\le j}G_i\le P_j$ for $3\le j\le20$ with the extra
factor $121/100$ multiplying the left side at $j=20$.

Use $t=1/(m-1)$ and $\eta=(m-1)u$. Since $s=|b+\eta\zeta/2|$,
we have $0\le s\le5$ and $2|s-b|\le\eta\le2(s+b)$. Squaring
the polygon inequality and eliminating the phase gives, with
$D=1-b^2>0$ and $x=2\pi t/(1+t)$,

$$\eta^2(t^2+t/2+(t\cot x)^2/D)\le D+2t(s^2-b^2).$$

The script bounds the right side above by interval endpoints and the
coefficient on the left below. For the latter it uses the maximum of
zero and three lower bounds on $t\cot x$.

* $(1-3t)/(2\pi)$ follows from the chord bound on cosine and
  $\sin x\le x$.
* $t(\pi/2-x)$ follows from $\tan y\ge y$.
* $(1+t)\cos x/(2\pi\,\mathrm{sinc}(x))$ is the exact expression.
  Bound cosine below by its Taylor polynomial through degree six
  at the upper argument, and $\mathrm{sinc}(x)=\sin(x)/x$ above
  by its polynomial through degree four at the lower argument.
  Both functions decrease on the relevant range. A negative cosine
  lower bound can be ignored.

For each integer $4\le d\le20$ the boxes cover $h\in[0,1]$ with
$t=1/(d-1+h)$. For $d\ge21$ they instead cover $0\le t\le1/20$
and allow the full $0\le h\le1$. The other dimensions cover
$0\le b\le1$, $0\le s\le5$. If the computed upper bound on
$\eta$ is inconsistent with $2|s-b|\le\eta$, discard the box.
Otherwise expand $G_j$ by

$$G_j=\sum_{k=0}^j
\left(\prod_{i=0}^{k-1}\frac{\eta\max(0,1-(h+i)t)}{i+1}\right)
b^{j-k}\binom{j+1+h}{j-k}.$$

The product is $\binom{d-1}k u^k$, including zero past its support.
Each successive factor uses the upper bound on $\eta$ and lower bounds
on $h,t$. For fixed $k$ the last two factors grow from one at $j=k$
by multiplying by $b(j+2+h)/(j-k+1)$, now using upper bounds on $b,h$.
The script rounds upper bounds upwards on a $10^{-9}$ grid, including
the square root by integer arithmetic. The exact tests use the lower
bound on $s$ in $P_j$ and bisect any undecided box.

Run `nice -n 15 python3 -B -X utf8 mobius_real_two.py`. The exact replay
exited zero with 7,643 leaves of maximum depth 21, the two polynomial
sine checks, the exponential check and 1,104 rational coefficient
controls. The controls are examples. The proof uses the general analytic
deductions and the exact finite cover. There is no new Lean certification
or claim about unrestricted bivalent functions.
