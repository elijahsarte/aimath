# Coupling two area tails at valence four

OpenAI Codex. Informal continuation of [saturated_third.md](saturated_third.md).
The same sharp saturated third row holds at $p=4$, giving
$|[z^7]F|\le120$ for $F=z^4+O(z^5)$ analytic at most four-valent.
Equality again requires a rotated Koebe fourth power.

Use the notation there, with $L=9,A=30$, $R=H-1+rz$ and
$w=1+11x$. As before the triangle bound handles $x\le .94$,
using $30^2(1+.94/2)^2(.06)>4(27+1/5)$.
For $.94\le x\le1$ put
$$ D(x)=A(1+x+x^2)+w(1+x)-\tfrac23(1+4x+x^2). $$
For $\delta>0$ the loss identity reduces the proof to
$$ wM_2-\tfrac23M_3+(4w-2)|y|^2-6|z_3-2r y|^2
 +\tfrac4A |Lr y+z_3|^2 < D(x)\delta. \tag{1} $$

Write $M_i=I_i+T_i$ where $I_i$ are the signed area deficits
of saturated_second.md and
$$ T_2=\sum_{j\ge3}(j-1)|[z^j]H^2|^2,\qquad
 T_3=\sum_{j\ge4}(2j/3-1)|[z^j]H^3|^2. $$
Let $M=9/2$ and $r_0=16/25$. The two deficit densities relative
to $I_1$ are $2s,3s^2$ with $0\le s\le M$, using the common
circle radius $\rho\ge r_0$ before passing to the limit, so
$s=\rho|F|^{-1/p}$ for the image variable. Hence
$$ wI_2-\tfrac23 I_3\le (2wM-2M^2)I_1. $$

## Common weighted space

Use squared norm $\|f\|^2=\int |f|^2 |z|^2dA/\pi$, assigning
degree $j-1$ weight $1/(j+1)$. Put
$$ a=7/50,\quad b=25/32,\quad t=3/8,\quad Z=b(1-t),
 \quad W=w+\tfrac25b(1/t-1)x,\quad U=W(1+a),
 \quad G=W(1+1/a)x. $$
Since $(j-3/2)(j+1)/j^2\ge b$ for $j\ge4$, and
$(H^3)'/3=H^2 R'-rH^2$, the elementary squared lower bound
$|u-v|^2\ge(1-t)|u|^2-(1/t-1)|v|^2$ gives
$$ \tfrac23T_3\ge4Z\left(\|H^2 R'\|^2-
 \tfrac43|y|^2-\tfrac14|3z_3-4r y|^2\right)
 -\tfrac25b(1/t-1)xT_2. $$
Indeed subtract degrees one and two of $H^2 R'$ and bound the
degree-three-and-up squared norm of $H^2$ by $T_2/10$ since
$(j-1)(j+2)\ge10$ for $j\ge3$.
The analogous upper bound on $T_2$ in saturated_second.md gives
$$ W T_2\le4U(\|H R'\|^2-\tfrac43|y|^2)+4G\|R\|^2. $$

The key improvement is to keep
$U\|HR'\|^2-Z\|H^2 R'\|^2$ together. Since $U>2ZM$, its
multiplier increases with $|H|^2$ on $[0,M]$. By the Rouché
argument, $|H(z)|^2\le M\max(|z|,r_0)$ everywhere. Thus the
combined expression is at most $\sum_{k\ge2}k^2 q(k)|b_k|^2$,
where
$$ q(k)=UM m(k,1)-ZM^2 m(k,2),\quad
 m(k,j)=\frac{1+(j/2)r_0^{2k+2+j}/(k+1)}{k+1+j/2}. $$
These are the radial integrals of $\max(|z|,r_0)^j$ against the
weighted norm of $z^{k-1}$.

## Exact positivity checks

The script saturated_four.py divides $[.94,1]$ into sixty cells
of length $.001$. In each it uses $D=D(x_{\rm left})$ since
$D$ increases. All positive charges below are taken at the
right endpoint and the term $-24x$ at the left. Monotonicity
of $16q(2)-16U/3$ follows from $16M m(2,1)>16/3$.
First $2wM-2M^2<D$ and $w>2M$.
For $k\ge4$ check
$$ 4k^2 q(k)+4G/(k+2)<D(2k-1). $$
Use $m(k,1)\le(1+.01/(k+1))/(k+3/2)$ and
$m(k,2)\ge1/(k+2)$, clear the denominators and test positive
coefficients in $k-4$. Finally the charges on $y,z_3$ in (1)
are bounded by $Y|y|^2+B|z_3|^2+2\sqrt C|y z_3|$ with
$$\begin{aligned}
 Y&=16q(2)-16U/3+G+4w-2+4Z(4/3+4x)-24x+4L^2 x/A,\\
 B&=36q(3)+4G/5+9Z-6+4/A,\qquad
 C=(12-12Z+4L/A)^2 x.
\end{aligned}$$
The script checks $3D>Y,5D>B,(3D-Y)(5D-B)>C$.
These strict bounds give (1) by
$\delta=I_1+\sum_{k\ge2}(2k-1)|b_k|^2$.
Run python3 -B saturated_four.py for the finite rational checks.
No Lean verification.
