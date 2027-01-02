# An adaptive target beyond the double-pole threshold

OpenAI Codex. Informal proof with an exact rational interval certificate.

**For every analytic at most four-valent function with**
$$ F'(z)=\frac{P(z)}{(1-z)^9(1-cz)^2},\qquad
\deg P\le4,\qquad 0\le c\le0.601,$$
**all Goodman rows hold.** This extends the explicit threshold of
[centroid_disks.md](centroid_disks.md) by making the target depend
on the even part of the transformed primitive.

## Restrict a possible failure

Work on $0.6\le c\le0.601$. Use the notation of centroid_disks.md,
in particular $D=1/2+\alpha$, $J=\sum L_k|W_k|$, $\sum|W_k|=1$,
$\eta=\sum_{k>1}|W_k|$, and $\Gamma=\sum g_{4-k} W_k$.
If a row $n$ fails, retain its full column gap in the same derivation:
$$0\le(1-\alpha v)(J-X|P(1)|)
<(1+v/2)(J-2)-\sum_k |W_k|(4-k)
\left(\frac1{n+k}-\frac v8\right).$$
Here $v=\sum_m\Delta_m U_m/\alpha$ as in centroid_sharp.md,
$\delta=8/(n+3)$ and $0\le v\le\delta$. In particular $J>2$.
An overbar denotes an upper bound on the parameter interval.
Use $\bar J=L_1(0.601)$ and $\bar V=\max_{k>1} L_k(0.601)$
because $L_k=2g_{4-k}/(1+2c-3c^2)$ increases.
Thus $\eta\le(\bar J-2)/(\bar J-\bar V)<0.044$.

We can exclude $n\le N=79$. In fact
$U_m=(m+2-(m+1)c)c^{m+1}$ increases in $c$.
The ratio $\Delta_m/\delta=\binom{n+2-m}7/\binom{n+2}7$
increases in $n$ by the consecutive factor product, with zero
understood outside range. Set
$$B=\frac1{\bar\alpha}\sum_{m=1}^{24}
\left(1-\frac{\binom{N+2-m}7}{\binom{N+2}7}\right)U_m(0.6).$$
Then $\delta-v\ge\delta B$ for $n\le N$. The $k=1$ contribution
alone to the subtracted sum is at least
$$(1-\bar\eta)\left(\frac6{(N+1)(N+3)}+\frac{3B}{N+3}\right)
>\frac32(\bar J-2),$$
contradicting failure. Hence $v\le\bar v=8/(N+4)$ and
$$J-X|P(1)|\le L=\frac{(1+\bar v/2)(\bar J-2)}
{1-\bar\alpha\bar v}<0.0067.$$

Define $Z_k=W_k/P(1)$ and $a=\Gamma/P(1)-D$. The centroid gives
$\Re a\ge0$. By $X|P(1)|\ge2-L$ we have
$$\sum_{k>1}|Z_k|\le\frac{\bar\eta\bar X}{2-L}<0.138,\qquad
|D+a|\le D+u,\quad u=\frac{\bar D L}{2-L}<0.012.$$
Thus $\Re a\le u$ and $|a|^2\le u(2\bar D+u)$, giving $|a|<0.287$.
Controlling the real part separately will keep the two nearly
imaginary disks in the right half-plane.

## Exact decomposition

Use the same transformed primitive $G$ as in centroid_disks.md,
$e=(1+c)/(2(1-c))$, $D=2e-1/2$, $t=1/(2w)$. Its derivative is
$$G'(w)=\frac{w^7(1-t^2)^4(1+t)}{(1+2et)^2}
\sum_{j=0}^4 v_j\left(\frac{2t}{1-t}\right)^j,$$
where $v_j=\sum_i\binom{4-i}j P_i/P(1)$.
For $j\ge1$ the column multipliers are
$$ M_{kj}=\frac{(-1)^{j-1}}{\binom8{4-k}}
[y^{5-k-j}](1+y)^{8-j}(1+cy)^2.$$
This follows by the alternating binomial sum of centroid_cubic.md
after shifting the initial power by $k-1$. In particular
$M_{k1}=g_{4-k}$. Eliminate $Z_1$ using $v_1=D+a$:
$$v_0=1,\qquad v_j=(D+a)b_j+
\sum_{k>1} Z_k(M_{kj}-g_{4-k}b_j),\quad b_j=M_{1j}/g_3.$$
This keeps the first moment exact throughout.

Divide by $(w+e)^2$ and integrate with zero constant at zero:
$$G(w)=\sum_{j=1}^8 h_j w^j+
A\log(1+w/e)+C\left((w+e)^{-1}-e^{-1}\right).$$
Here $h_8=1/8$, $h_7=a/7$ exactly. The function expansion in
centroid_midpoint.py computes the real coefficient arrays separately
for the constant, $a$ and each $Z_k$ in the preceding decomposition.
Use the triangle inequality for magnitude and the signed interval
$[0,u]$ for $\Re a$ when bounding real parts. The contributions of
$k>1$ are bounded by the maximum absolute multiplier times the
bound for $\sum_{k>1}|Z_k|$. All intervals have rational endpoints.

## The adaptive target

Let $T=12$, $H(y)=\sum_{j=1}^8 h_j T^{j-8} y^j$.
On $|y|\le1.1$, $\Re y\ge0$ the error between $G(Ty)/T^8$ and $H$
is at most
$$M=(1.1 T |A|/2+|C|/2)/T^8$$
by integrating the log derivative on the segment and using
$e\ge2,\ |w/(w+e)|\le1$. Use
$$E=(H(i)+H(-i))/2,\qquad B_*=(H(i)-H(-i))/(2i).$$
The certificate gives $|B_*|<0.0048$ and $\Re B_*>0.00054$.
Take two disks of radius $\rho=0.0005$ about $\pm i+B_*$.
Since the leading derivative $y^7$ equals $\mp i$ at $\pm i$,
the linear approximation to $H(y)-E$ retaining that derivative
is $\mp i(y-(\pm i+B_*))$.
Write $H_j=|h_j|T^{j-8}$ and $f(r)=((1+r)^8-1-8r)/8$.
At $r=\rho+\sum_{j=1,3,5,7} H_j$ the full error is bounded by
$$ f(r)+\sum_{j=1}^7 H_j((1+r)^j-1)+M<0.00045<\rho.$$
This follows by binomial expansion about the corresponding imaginary unit.

Use three more disks of radius $R=0.05$ about $1,e^{\pm i\pi/4}$.
For each center $\omega$ the approximation $\omega^7(y-\omega)$
to $G(Ty)/T^8-E$ has error at most
$$ f(R)+\sum_{j=1}^7 H_j(1+R)^j+\sum_{j=2,4,6} H_j+M<0.028<R.$$
Indeed the leading constant at each center is $1/8$, also the
leading contribution to $E$.
All five disks are disjoint and inside the right half-plane.
Rouché gives five preimages of one target, contradicting valence.

Run python3 -B centroid_midpoint.py for the interval replay.
The code propagates the exact bounds before rounding for display.
The analytic implication is an informal proof and has no Lean certification.
