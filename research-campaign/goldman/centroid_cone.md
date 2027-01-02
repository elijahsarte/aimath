# Complex inputs with constrained high coefficients

OpenAI Codex. Informal deductions from the perturbation argument of
[centroid_one.md](centroid_one.md). Normalize $\sum|W_k|=1$ in its
notation, put $S=\sum W_k$ and assume $p$ sufficiently large depending
only on the fixed excess degree $d\ge1$. If $S=0$, the earlier
concentration theorem already excludes failure. Otherwise write
$$ b_j=[z^{p+j}]A/S\ (1\le j\le d),\qquad r=\lfloor(d+1)/2\rfloor. $$

**Complex-coefficient theorem.** Every Goodman row holds if
$b_1,\ldots,b_r$ are real. The remaining excess coefficients and all
initial inputs may be complex. The same is true if the vector
$(\Im b_1,\ldots,\Im b_d)$ belongs to any fixed closed cone containing
no nonzero vector supported on the first $r$ coordinates, with a
threshold depending also on the cone. For example, arbitrary excess
phases are allowed when the Euclidean norm of the first $r$ imaginary
parts is at most a fixed multiple of that of the later ones.

For $d=1$ there is also an input-independent sign test relative to $S$.
All rows hold when $\Re b_1\ge0$. More sharply put
$$ c_1=\sum_k |W_k|\left(\frac{p-k}{p+k+1}
         +\frac{(p-k)(p-k-1)}{(p+k+1)(p+k+2)}\right). $$
For any fixed $0<\epsilon<1/2$ failures are excluded whenever
$$ |\Re b_1+c_1+(\Im b_1)^2/2|\ge\epsilon(\Im b_1)^2. $$
As usual the zero function is trivial and a nonconstant primitive
has some nonzero input by valence.

## Degree of the imaginary tangent

Apply centroid_one.md up to $K=0$ without assuming reality.
Write $P=(1+z)J$, where $J$ is a real polynomial of degree at most
$d-1$. The resulting identity is
$$ D(z)+\alpha P(z)-(-z)^d(1-z)\int\frac{d\gamma(x)}{1+\theta_x z}
            +z(1+z)J(z)^2/2=0. $$
At any coefficient of degree $d+l$ with $d+l>2d$, only the integral
can contribute. The absolute coefficient is
$\int (1+\theta_x)\theta_x^{l-1}\,d\gamma(x)$. Its vanishing forces
$\gamma=m\delta_1$, $m\ge0$. Consequently $2\deg J+2\le d+1$
when $J\ne0$. Also $P$ cannot vanish, since then the coefficient of
degree $d+1$ forces $m=0$, followed by $D=0$, $\alpha=0$, $\eta=0$
as before. Thus $1\le\deg P\le r$. When $m>0$, $d$ must be odd,
$\deg P=r$, and its leading coefficient squared is $2m$, by comparing
the coefficients of degree $d+1$.

## Returning to the original coordinates

For any fixed $j\ge1$ put $c_j=\sum |W_k|(a_j+a_{j+1})$.
Along the normalized failure subsequence,
$$ \frac{\Im b_j}{\sigma}\to[z^j]P,\qquad
 \frac{\Re b_j-(-1)^j c_j}{\rho}\to-[z^j]\,z(1+z)J^2/2
 \qquad(1\le j\le d). $$
Indeed $b_j=[z^j](V_p+\sum W_k G_k)/S$, and
$[z^j]G_k=(-1)^j(a_j+a_{j+1})$. By the concentration of the
imaginary measures at scale $\sigma$ and of $\eta$ at one,
$\sum W_k(a_j+a_{j+1})$ has imaginary part $o(\sigma)$ and real
part $c_j+o(\rho)$, since both binomial ratios tend to zero there.
Dividing by $S=1+i\alpha\sigma+o(\sigma)$ preserves these estimates
since $c_j\to0$ and $\Re S=1+O(\rho)$. The real coefficient limit of
$V_p/S$ at scale $\rho$ is $V+\alpha P=-z(1+z)J^2/2$, and the
imaginary limit at scale $\sigma$ is $P$.

The positive-degree part of $P$ is nonzero and supported on the
first $r$ coordinates. This contradicts membership in the stipulated
cone. For $d=1$ the polynomial $J$ is a nonzero constant, giving
$(\Re b_1+c_1)/(\Im b_1)^2\to-1/2$ with nonzero denominator for
all sufficiently large indices. Both additional conclusions follow.

centroid_cone.py checks coefficient signs and degree restrictions
by exact rational arithmetic. No general formal certification or
effective threshold is claimed.
