# A uniform allowance for extra sign changes

OpenAI Codex. Informal consequence of [projection_hook.md](projection_hook.md).
Use the same $W,w_j,N=2p$ on one circle, but choose any $N$
unit nodes $x_i$ with repetitions allowed, independent of the
sign changes. Put
$$ Q(z)=\prod(z-x_i),\quad
 \delta=1-\left|\sum x_i/N\right|^2,\quad
 B=\sum_{k=1}^p2\binom N{p-k}|w_k|. $$
All Goodman rows for the rescaled analytic function hold provided
$$ \int |Q(e^{i\theta})W(\theta)|\,d\sigma
       \le(1+2\delta/9)B. \tag{1} $$
It suffices that on circles tending to one the limsup of the
left side minus the right side is nonpositive. The projection
and nodes can vary. In particular, after a fixed phase rotation
making $z^{-p}QW$ real with nonnegative integral, its negative
part can have mass up to $\delta B/9$ without invalidating the
test. Indeed its signed integral is bounded above by $B$.

## Rows beyond the first

Let $h_j$ be as in projection_hook.md. For $j\ge1$,
$$ \frac{|h_j|}{\binom{N+j-1}j}\le
 \sqrt{1-\frac N{N+1}\delta}\le1-\frac N{2(N+1)}\delta. $$
To see this take a uniform probability vector $U$ on the simplex.
The expectation of $(\sum U_i x_i)^j$ is the normalized $h_j$,
since its multinomial factors cancel against
$\mathbb E\prod U_i^{a_i}=(N-1)!\prod a_i!/(N+j-1)!$.
The modulus of the linear sum is at most one. Cauchy–Schwarz
and its exact second moment give the displayed result.
Thus for $t\ge2$ the quotient polynomial $A$ obeys
$$ |A|\le H-(H-1)\frac N{2(N+1)}\delta
       \le H(1-2\delta/9) $$
because $H\ge N+1$ and $N\ge2$. This absorbs the factor in (1)
in every such row. The hook bounds are unchanged.

## First row

For $1\le l<N$ the elementary symmetric functions satisfy
$$ |e_l|\le\binom Nl\left(1-\frac{N\delta}{4(N-1)}\right). $$
Take a uniform $l$-subset and let $X$ be its product of nodes.
Swap one uniform included index with a uniform excluded index,
giving $Y$ with the same law. Then
$$ 2N\delta/(N-1)=\mathbb E|X-Y|^2
 \le4\mathbb E|X-\mathbb E X|^2=4(1-|\mathbb E X|^2). $$
This gives the stated bound. Since $t=1$, $L_j=e_{j+1}$ with
$e_{N+1}=0$. For each $j=p-k$ we need savings of
$4\delta\binom Nj/9$ from $|L_j|+|L_{N-j}|$.

* At $j=0$ use $N-|e_1|\ge N\delta/2$.
* At $j=1$, necessarily $N\ge4$, the saving from $e_2$ alone
  divided by $\binom N1$ is at least $N\delta/8$.
* For $2\le j<p$ both symmetric indices are interior. The sum
  of binomial sizes divided by $\binom Nj$ is
  $(N-j)/(j+1)+j/(N-j+1)\ge2p/(p+1)$ by convexity.
  This gives the requisite saving since
  $p^2/((2p-1)(p+1))\ge4/9$ by $(p-2)^2\ge0$.

As $H=1$ in this row, the extra measure cost is absorbed here
as well. The limsup version follows since $H$ is fixed for each
individual row.

Run python3 -B projection_error.py for finite exact checks.
The premise is a sufficient condition and is not known here
to follow from valence.
