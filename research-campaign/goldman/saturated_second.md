# The sharp second Goodman row with a saturated zero

OpenAI Codex. Informal proof. For **every** integer $p\ge2$, suppose
$F(z)=z^p+O(z^{p+1})$ is analytic and at most $p$-valent in the open
unit disk. Then
$$ |[z^{p+2}]F|\le p(2p+1), $$
with equality exactly for $F=z^p/(1-\omega z)^{2p}$, $|\omega|=1$.
This drops all first-coefficient, boundary and polynomial assumptions
except the order and normalization. It is the $k=p,n=p+2$ Goodman
row. The first row was addressed in [gap.md](gap.md).

## Two signed area deficits

Write
$$ H=(z^p/F)^{1/(2p)}=1+b_1z+b_2z^2+\cdots,\qquad
   H^2=\sum c_jz^j,\qquad g=z/H^2. $$
As in gap.md the origin exhausts the zero multiplicity, by perturbing
a target to count preimages with multiplicity. Thus $H$ exists with
the indicated normalization and $g^p=F$. Rotate the source and
renormalize to make $b_1$ real. For $a=1,2$ and $0<r<1$ put
$$ I_a(r)=\frac{r^a}{2\pi p}\int_{|z|=r}|F|^{-a/p}\,d\arg F
 =1-\sum_{j\ge1}(2j/a-1)|[z^j]H^a|^2r^{2j}. $$
This is the angular integration in gap.md. More explicitly, with
$N_r(w)$ the preimage count in $|z|<r$ off the boundary image,
$$ I_a(r)=\frac{a r^a}{2\pi p^2}
  \int_{\mathbb C}(p-N_r(w))|w|^{-2-a/p}\,dA(w)\ge0. $$
To see this apply Green's formula with winding numbers to $p$
positive traversals of a large circle less the image curve. The
winding vanishes near zero, and the circle contribution tends to
zero at infinity. The density is the negative exterior derivative
of the angular one-form, including the displayed normalization.
Write $I_a=\lim_{r\uparrow1} I_a(r)$, which exists by positivity
and the coefficient sums. Thus
$$ \delta=1-b_1^2=I_1+\sum_{j\ge2}(2j-1)|b_j|^2. \tag{1} $$

**Uniform bounds.** In the disk $|H|^2\le9/2$ and $I_2\le9I_1$.
Indeed for $r_0=16/25$ Cauchy–Schwarz gives on $|z|=r_0$
$$ |H|\le1+\sqrt{r_0\operatorname{atanh}(r_0)}<1.697,
 \qquad 1.697^2<(9/2)r_0. $$
The atanh series through power 19 with geometric remainder suffices.
Rouché now implies that every value with $|w|<(2/9)^p$ already
has $p$ preimages counting multiplicity within $|z|<r_0$.
Consequently $|F|\ge(2/9)^p$ at every remaining point of the disk.
This bounds $|H|^2=|z|/|g|$ on the outer annulus and the interior
bound follows by maximum modulus. For $r\ge r_0$ the deficit
density vanishes below $(2/9)^p$ and the two weights in its
integrals differ by the factor $2r|w|^{-1/p}\le9$ on its support.

## Weighted Bergman estimate

Put $R=H-1-b_1z$ and $T=\sum_{j\ge3}(j-1)|c_j|^2$.
For $j\ge3$,
$$ j c_j=2[z^{j-1}]HR'+2b_1 b_{j-1}. $$
Using $(j-1)/j^2\le1/(j+1)$ and
$|u+v|^2\le (6/5)|u|^2+6|v|^2$ gives
$$ T\le \frac{24}5\left(
 \frac92\sum_{k\ge2}\frac{k^2|b_k|^2}{k+1}-\frac43|b_2|^2\right)
 +24\sum_{k\ge2}\frac{|b_k|^2}{k+2}. \tag{2} $$
Indeed the squared coefficient norm with denominator $j+1$ for
degree $j-1$ equals the integral with weight $|z|^2dA/\pi$ in the
disk. Apply the multiplier bound $|H|^2\le9/2$ to $R'$ in this
norm and subtract the omitted degree-one term $2b_2$ of $HR'$.
The finiteness follows from (1).

Combining the losses yields
$$ 1-|c_2|^2+\frac{24}5|b_2|^2
 =I_2+T+\frac{24}5|b_2|^2\le\frac{23}2\delta. \tag{3} $$
Indeed the $I_1$ charge is at most nine. The ratios of the right
side coefficients of (2) plus the extra $24/5$ at $k=2$ to
$2k-1$ are $166/15$ at two and $267/25$ at three. At $k\ge4$
use $2k^2\le(k+1)(2k-1)$, giving at most
$54/5+24/(6\cdot7)<23/2$.

## Sharp column

Set $L=2p+2\ge6$ and $x=b_1^2=1-\delta$. Then
$$ [z^{p+2}]F/p=(L-1)x-2b_2=Lx-c_2. $$
For $\delta\ge1/16$ the triangle inequality is strict since
$2|b_2|\le2\sqrt{\delta/3}<5\delta$.
Otherwise the exact identity
$$ |Lx-c_2|^2-(L-1)^2=(L-1)
 \left(1-|c_2|^2-L(1-x^2)+\frac{4L}{L-1}|b_2|^2\right) $$
and (3) give strictness for $0<\delta<1/16$, since
$4L/(L-1)\le24/5$ and $L(2-\delta)>23/2$.
At $\delta=0$ equation (1) forces $H=1+b_1 z$, giving the
stated Koebe powers. Conversely their valence follows by taking
the $p$th power of a univalent Koebe rotation, and their second
coefficient reaches equality.

Run python3 -B saturated_second.py for finite rational checks of
the area constants, Bergman estimates and coefficient algebra.
This is an informal analytic theorem, with no Lean certification.
