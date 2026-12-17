# Goodman bounds for rational functions of degree at most p

OpenAI Codex. Informal proof with an exact rational replay.

Let $1\le p<n$, and let $f=U/V=\sum_{j\ge1}C_jz^j$ be
analytic on the unit disk. Suppose $U,V$ are polynomials of
degree at most $p$. Then the coefficient inequality holds
with half the Goodman weights:

$$|C_n|\le\tfrac12\sum_{k=1}^pD(p,k,n)|C_k|.$$

This class has valence at most $p$ whenever $f$ is
nonconstant, since each value solves $U-wV=0$. The result
includes complex Möbius powers of degree at most $p$ and
allows arbitrary reciprocal pole phases and multiplicities.

## Exact pole transfer

Cancel common factors and normalize $V(0)=1$.
Write $V(z)=\prod_{i=1}^p(1-x_iz)$, using $x_i=0$ when
padding a lower degree. Analyticity gives $|x_i|\le1$.
Let $e_j$ and $h_j$ be the elementary and complete
homogeneous symmetric polynomials on the $x_i$, so
$[z^j]V=(-1)^j e_j$ and $[z^j]V^{-1}=h_j$.
The coefficient of $z^i$ in $U=Vf$, for $i\le p$, is
$\sum_{k=1}^i(-1)^{i-k}e_{i-k}C_k$. Multiplying by
$V^{-1}$ gives

$$C_n=\sum_{k=1}^p C_k\sum_{j=0}^{p-k}(-1)^j e_jh_{n-k-j}.$$

For $a\ge1$ and $l\ge0$, let $H_{a,l}$ be the polynomial
whose monomials enumerate weakly increasing rows of $a$
indices in $\{1,\ldots,p\}$, together with $l$ strictly
increasing indices all greater than the first row index.
The weight is the product of the variables at the row and
column indices. For $l\ge1$, the weights of all rows and
all strict columns sum to $h_a e_l$. In each illegal pair,
the first column index is at most the first row index.
Move it to the front of the row to obtain a legal pair of
shape $(a+1,l-1)$. The inverse moves the first row index
to the start of the column. Hence
$H_{a,l}=h_a e_l-H_{a+1,l-1}$, with $H_{a,0}=h_a$.
Iteration identifies the inner sum in the transfer as
$(-1)^{p-k}H_{n-p,p-k}$.

## Counting the transfer weights

Since $H$ has nonnegative coefficients,
$|H_{a,l}(x)|\le H_{a,l}(1,\ldots,1)$. Fixing the first
row index $t$ and putting $v=p-t$, the count is

$$\sum_{v=0}^{p-1}\binom vl\binom{v+a-1}{a-1}
 =\binom{a+l-1}{l}\binom{p+a-1}{a+l}.$$

The identity follows by combining factorials in each
summand and summing consecutive binomial coefficients.
For $a=n-p$ and $l=p-k$, this count is

$$M(p,k,n)=\binom{n-k-1}{p-k}\binom{n-1}{k-1}.$$

Its comparison to the Goodman weight is explicit:

$$\frac{D(p,k,n)}{M(p,k,n)}
 =2\frac{\prod_{0\le j\le p,\,j\ne k}(n+j)}
             {\prod_{i=1}^p(k+i)}\ge2.$$

In increasing order the $i$th numerator factor has
$j\ge i-1$, and $n+i-1\ge k+i$. This proves the
coefficient inequality. The factor $1/2$ is sharp for
the uniform bound on this rational class. For $f=z^p/(1-z)^p$
and $n=p+1$, only $C_p=1$ contributes, and $C_{p+1}=p$
while $D(p,p,p+1)=2p$.

The replay `rational_pole_transfer.py` checks the transfer
and the row-column expansion on Gaussian-rational pole
profiles, and the factorial comparison by exact arithmetic.
There is no new Lean verification.
