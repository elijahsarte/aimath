# Oscillation transport without bounded boundary variation

OpenAI Codex. Informal extension of [projection_pairs.md](projection_pairs.md).
Write $U=\Re(e^{-i\alpha}F)$ on a circle, $W=U'$, with derivatives
taken in the angular parameter. Put $S(\theta)=\omega z^{-p}Q(z)$
with $z=e^{i\theta}$, where $|\omega|=1$ makes $S$ real and
$\int SW\,d\sigma\ge0$. Keep $N,\delta,B$ as in projection_pairs.md.
Assume the unit nodes have diameter $\Delta>0$. Define
$$ J(\theta)=S(\theta)U(\theta)
             -\int_0^\theta S'(s)U(s)\,ds,\qquad
 m=J(2\pi)-J(0). $$
Then $0\le m\le 2\pi B$ by the Fourier budget of projection_hook.md.

**Criterion.** Every Goodman row holds on this circle if there
is a nondecreasing $V$ with $V(\theta+2\pi)=V(\theta)+m$ and
$$ \int |J-V|\,d\sigma\le \frac{\delta\Delta B}{4}. \tag{1} $$
As usual this means the rows for the radially rescaled function.
The test can instead be applied on the unit circle itself to
an analytic function continuous on the closed disk. No boundary
derivative or total variation need exist in that version. One
can even use an integrable trace when $F(rz)$ converges to it
in $L^1(d\sigma)$, extending $J$ by its period increment.
The constant of integration in $J$ can be absorbed into $V$.

## Derivative of the normalized quotient

For $n=p+t$, $t\ge1$, use the hook quotient
$A=\sum_{l=1}^t h_{t-l}z^l$ with budget $H=\binom{N+t-1}{t-1}$.
Take nodes $x,y$ separated by $\Delta$. Removing just one indexed
node as indicated, generating functions give
$$ (x-y)h_j=x h_j(\widehat y)-y h_j(\widehat x). $$
Thus $|h_j|\le(2/\Delta)\binom{N+j-2}j$ for all $j\ge0$, and
$$ \left|\frac{dA}{d\theta}\right|
 \le\frac2\Delta\sum_{l=1}^t l\binom{N+t-l-2}{t-l}
 =\frac{2H}{\Delta}. $$
The convolution is the coefficient of degree $t-1$ in
$(1-z)^{-2}(1-z)^{-(N-1)}$. The resulting bound for $A/H$
is independent of both row number and valence parameter.

## Saving in the unperturbed budget

In projection_hook.md the cost for the positive measure term
was $HB$, besides the two hook terms per column. With the same
bound $m/(2\pi)\le B$ for its mass, the combined cost actually
saves $H\delta B/2$ compared to that proof.

* For $t=1$ the paired hook terms save $\delta\binom Nj$ per
  unit $|w_k|$, $j=p-k$, by projection_pairs.md.
* At $t=2$ the quotient saves $N\delta B/2$, and the distinct
  letter estimate there gives another $\delta B/2$ from the hooks.
* At $t\ge3$ the quotient alone saves $H\delta B/2$.

Now $J'=SW$ as distributions. In the division identity the
term to be bounded is $\overline\omega\int A J'\,d\sigma$.
The derivative of $V$ is a positive periodic measure of mass
$m$ per period. Periodic integration by parts against $J-V$
adds at most
$$ \frac{2H}{\Delta}\int |J-V|\,d\sigma. $$
This fits the saving above, proving the criterion. For integrable
boundary traces all these operations are pairings with smooth
trigonometric polynomials. Their Fourier identities follow by
radial $L^1$ convergence. On an exhaustion it suffices that
the limsup of $2\int|J-V|\,d\sigma/\Delta-\delta B/2$ be
nonpositive, by passing to the limit separately in each fixed row.

For smooth data one may match the negative part of
$SW\,d\sigma$ to a submeasure of the positive part. The test
succeeds if a coupling has mean transportation cost (total mass
times mean angular distance) at most $\delta\Delta B/4$. This
sufficient version follows directly from the derivative bound and
the remaining positive mass. Local excursions cost proportionally
to their width, unlike an unweighted test.

## An example beyond total variation

Take $F(z)=z+\epsilon\sum_{j\ge1}j^{-2}z^{4^j}$ and $p=1$.
The boundary series converges uniformly. Take $U=\Re F$ and
$S=-2\sin\theta$, using the antipodal pair $\{1,-1\}$.
Then $\delta=1,\Delta=2,B=1$. For $U_0=\cos\theta$ the
corresponding $J_0$ is nondecreasing. Its increment still equals
that of $J$, since the extra frequencies do not contribute. Thus
$V=J_0$ works when $|\epsilon|\le1/40$, as
$|J-J_0|\le(2+8)2|\epsilon|$. For any nonzero such $\epsilon$,
the Fourier coefficients of $SW$ at $4^j+1$ are unbounded in
modulus, hence this distribution is not a finite measure. For
real $\epsilon$ their magnitudes are $|\epsilon|4^j/(2j^2)$.
This illustrates the test's additional scope. It makes no
valence assertion about the example.

Run python3 -B projection_transport.py for finite exact algebra
checks. The general boundary argument is informal. It remains
unknown here whether valence alone supplies a suitable $V$.
