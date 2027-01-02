# Goodman from valence at a single boundary pole

OpenAI Codex. Informal all-order proof using the actual valence assumption.

Suppose $p\ge1$ and $F(0)=0$ has at most $p$ distinct preimages of each
value in the open unit disk. Suppose also

$$ F'(z)=\frac{A(z)}{(1-z)^{2p+1}},\qquad\deg A\le p.$$

Then **all Goodman rows hold**, for arbitrary complex coefficients.
Rotation puts the pole at any boundary point. Equivalently, the class
consists of $F=R(z)/(1-z)^{2p}$ up to an additive constant with
$\deg R\le p$. In fact $w=1/(1-z)$ changes the derivative to
$w^{2p-1}A(1-1/w)$, whose integral is a polynomial with nonconstant
terms of degrees $p$ through $2p$. This gives the equivalence in one
direction and differentiation gives the other.

## What valence forces

Write $U=A(1)$. If $U\ne0$, the polynomial in $w$ representing $F$ has
leading terms

$$ G(w)=\frac{U}{2p}w^{2p}-\frac{A'(1)}{2p-1}w^{2p-1}+\cdots.$$

Set $c=A'(1)/((2p-1)U)$. Necessarily $\Re c\le1/2$. Indeed,
$G(c+v)$ has vanishing term of degree $2p-1$. For large real $T>0$
the equation $G(w)=U(iT)^{2p}/(2p)$ therefore has roots

$$ w=c+T\omega+O(1/T),\qquad \omega^{2p}=i^{2p}.$$

To justify the error, put $w=c+Tu$ and divide by $UT^{2p}/(2p)$.
The limiting roots are simple and all remaining terms have order
at least two in $1/T$, so the implicit function theorem applies.
Exactly $p-1$ directions have positive real part and two are purely
imaginary. If $\Re c>1/2$ this gives at least $p+1$ distinct roots in
$\Re w>1/2$, the image of the open disk. This contradicts valence.

In particular $|U|\le2|pU-A'(1)|$, since for $U\ne0$ the ratio
$(pU-A'(1))/U$ has real part at least $1/2$. The inequality is
automatic if $U=0$, including all lower pole orders in the class.

## Exact columns

Write $F=\sum C_jz^j$, $d=2p+1$, and for $1\le k\le p$ let
$s=p-k$ and $W_k=(-1)^s\binom{2p}s k C_k$. For $n=p+t>p$ put
$h=\binom{n+p-1}{t-1}$. The identities needed are

$$pU-A'(1)=\sum_{k=1}^p\frac{p+k}{2p}W_k,\qquad
\frac{nC_n}{h}=U+\sum_{k=1}^p\frac{p+k}{n-k}W_k.$$

Indeed $A$ is determined modulo $z^p$ by the initial coefficients,
hence is a sum of the columns

$$ k C_k z^{k-1}\sum_{i=0}^s(-1)^i\binom di z^i$$

and a free term $Bz^p$. Each column at one gives $W_k$, by the
alternating binomial sum. Its derivative at one gives
$(k-1+ds/(d-1))W_k$, using $i\binom di=d\binom{d-1}{i-1}$.
This proves the first identity since the free term cancels.
By the [hook formula](rational_pole_transfer.md) with $d$ poles equal
to one, the contribution to $nC_n$ is

$$ (-1)^s k C_k \binom{t+s-1}s\binom{d+t-1}{t+s}
=hW_k\frac{n+p}{n-k}.$$

The free term contributes $hB$ and $B=U-\sum W_k$, proving the
second identity.

## Conclusion

The valence bound and first identity give
$|U|\le\sum_k(p+k)|W_k|/p$. In the second identity use

$$\frac{p+k}{p}+\frac{p+k}{n-k}
\le\frac{n+p}{n+k}+\frac{n+p}{n-k}
=\frac{2n(n+p)}{n^2-k^2}.$$

Indeed the difference of right and left is
$1+(n+p)/(n+k)-(p+k)/p\ge0$. Multiplication by
$h|W_k|/n$ converts the right side exactly to $D(p,k,n)|C_k|$.
This proves the claim. Equality in every row occurs for the pth
power of Koebe.

For the [failed unrestricted column](derivative_hook.md) at $p=2$,
$A=(1+3z/4)(1-23z/4)$, the centroid is
$(3/7+23/19)/3>1/2$, explicitly excluding bivalence.

Exact Python controls via python3 -B centroid.py cover 6,300 column
checks and 330 rational rows. The positive-parameter examples
$((z+a)/(1-z)^2)^p$ for $a\ge0$ have the required valence since
$(1+a)w^2-w$ is injective on $\Re w>1/2$ by the sum of its roots.
The general argument has no Lean certification.
