# Abel summation of the signed area polynomial

OpenAI Codex. Informal proof that for analytic at most $p$-valent
$F=z^p+O(z^{p+1})$ in the unit disk, $p\ge2$,
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},
 \qquad j\ge1,\quad 9(j-1)\le2p-1. $$
Equality holds precisely at rotated Koebe powers.
This improves [saturated_split.md](saturated_split.md). Combine a
whole initial segment of moments into one polynomial before
estimating its nonlinear terms.

## Ratios

Keep $H=1-rz+\sum_{l\ge2}b_lz^l$, $\delta=1-r^2$,
$q_j$ and $d_{jl}$ from saturated_signed.md. Put $u=.1$ and use
the bounds of saturated_split.md with direct cutoff $.974$,
$m=.944,b=.12$. Cauchy–Schwarz gives the strict direct bound
through the cutoff and above it $|q_i-r|\le b\sqrt\delta$,
$|q_i|>m$. The phase cost for replacing reciprocal products by
their moduli is at most $.125(1.01)b\delta/m$.

For $.974\le r\le .9995$ write $t=-\Re b_2/\delta<2$. With
$Z=\Re b_3$ the same third lower estimate gives, when $t\ge0$,
$$ -6r^3 Z/\delta\le 9.8+18t-(4.55/8)(3.79t+1.78)^2. $$
Consequently $-Z/\delta\le2.1$, improving to 1 for $t\ge1.55$
and zero for $t\ge1.81$. The first bound for $t<0$ follows from
$-6r^3 Z/\delta\le 6$. Degrees four onward cost $.054\delta$
by Cauchy–Schwarz. Including phase, $\Re(q_j-r)<.473\delta$.
This suffices by $2(.473)+b^2<1$.

Henceforth $.9995\le r<1$. Then $\sqrt\delta<.032$ and
$v=.101>u/(r-b\sqrt\delta)$. With
$c_l=d_{jl}/|q_{j-1}\cdots q_{j-l+1}|$, the sequence
$c_l/(lv^{l-1})$ is nonnegative, at most one and nonincreasing
by the consecutive ratio comparison of saturated_pair.md.
Thus $-\sum c_l\Re b_l$ is a convex combination of zero and
$$ S_k=-\sum_{l=2}^k lv^{l-1}\Re b_l. $$
For $k=2$ this costs at most $.39\delta$ by saturated_frequency.md.

## The area polynomial

For a real polynomial $f(x)=\sum_a w_a x^a$ without constant term,
write $A=f'$ and define
$$ Q_f(H)=\int_{\partial\mathbb D} f(|H|^2)
             -2\int_{\mathbb D} A(|H|^2)|H'|^2, $$
with normalized boundary and disk measures. This is precisely
$\sum_a w_a I_a$ by Parseval and the Dirichlet formula. In
saturated_second.md use radius $.9$ and
$|H|\le1+.9+\sqrt{.52\delta}$ there to get $|H|^2\le M=4.125$
throughout and the corresponding radial support bound. Therefore
$Q_f(H)\le(\max_{[0,M]} A)I_1$ when the maximum is nonnegative,
by integrating the combined weights in the common radial density.

Set $P=1-z$, $R=H-P$. For $1\le a\le k$ take
$$ w_a=\frac{(-1)^a}{2a}\sum_{l=\max(2,a)}^k
          {l+a-2\choose 2a-2}lv^{l-1}. $$
Then $S_k=DQ_f(P)[R]$ by saturated_window.md and
$D_{la}(2a-1)/(2l-1)={l+a-2\choose 2a-2}$.
Also $Q_f(P)=0$. For $3\le k\le14$ the first monomial contributes
$2w_1(1-r)\le-.116\delta$. Remove it and henceforth use $f,A$
for the remaining polynomial. Bernstein coefficients on $[0,M]$
give the respective absolute bounds $.37,.20,.10,.10$ for
$A,A',A'',A'''$.

## The quadratic terms

In the negative of the second-order remainder
$DQ_f(P)[R]-Q_f(H)$ keep the entire term
$2\int A(|H|^2)|R'|^2$, charging at most $.74\sum i|R_i|^2$.
Use the quadratic Taylor terms in everything else for now.
Writing $l=a-1,d=j-i$, for $i\le j$ the remaining quadratic
matrix for monomial $a$ has coefficients
$$\begin{aligned}
 T_{ij}&=a(i+j-1){2l\choose l+d}
   -2aij\sum_{h=d}^l{l\choose h}{l\choose h-d}/(i+h),\\
 U_{ij}&= -l\sum_{k=i+j}^a(a-2k){a\choose k}{a-2\choose k-i-j}.
\end{aligned}$$
Here $T,U$ are symmetric, weighted by $w_a(-1)^{j-i}$ and multiply
$\Re(R_i\bar R_j)$ and $\Re(R_i R_j)$ respectively, summing over
ordered pairs. Indeed the signed square of $aP^{a-1}R$ contributes
the first term of $T$ by binomial convolution (average index
$(i+j+l)/2$). The second term removes $2a\int |P|^{2l}|R'|^2$
already handled above. Pairing $P^a$ with the quadratic part
$\binom a2 P^{a-2}R^2$ gives $U$.

Sum the matrices before taking absolute values. Keep the sign of
the Hermitian diagonal and bound off-diagonal terms by weighted
Young with row multipliers $g_j/g_i$, $g_1=1/20$ and $g_i=1$
thereafter. Including $.74i$ on each diagonal, rows through 54
cost at most 3 at $i=1$ and $.48(2i-1)$ thereafter. On rows
$i\ge55$, $U=0$ and $|T_{ij}|\le a^2{2l\choose l+d}$ for
$i\le j$. Indeed the average of
$i+j-1-2ij/(i+h)=2h-d-1-2h(h-d)/(i+h)$ lies between $-l-1$
and $l-1$ by the mean $(l+d)/2$ of $h$ and $0\le h-d\le l$.
Use symmetry for $i>j$. The absolute row sum therefore costs
at most $\sum|w_a|a^24^{a-1}$ in addition to $.74i$,
again below $.48(2i-1)$. Including $Q_f(H)\le .37 I_1$
gives $.48\delta+3(1-r)^2$ by the first area identity.

## Nonlinear and tail bounds

In units of $\sqrt\delta$ the boundary and planar norms of $R$
and the planar norm of $R'$ are bounded respectively by
$h=.59,j=.34,d=.83$. Also $\|R^2\|_{\partial}\le t\delta$
with $t=.42$. For the part with both degrees at least two
Cauchy–Schwarz on the convolution costs
$\sum_{i=2}^{n-2}1/(2i-1)/(n-1)$ in the squared estimate.
This decreases from six onward (the next summand is below the
previous average), and the maximum is below $.39^2$.
Add $2(.016)h+.016^2$ for degree one since
$(1-r)/\sqrt\delta<.016$.

For any $G$, the third derivative of $G(|P+tR|^2)$ in the real
parameter is bounded in modulus by
$(12B\sup|G''|+8B^3\sup|G'''|)|R|^3$ with $B=2.04>\sqrt M$.
Use this for $G=f$ on the boundary and $G=A$ on the disk.
For the mixed term with $R'$ use the second derivative bound
$(2\sup|A'|+4M\sup|A''|)|R|^2$. The total Taylor error by
Cauchy–Schwarz is below $.076\delta$.

For $k>14$ the tail of the original derivative polynomial,
including its constant term, and its first three derivatives
are bounded by $\epsilon=.0002$ on $[0,M]$. Indeed
$$ \sum_{l\ge1}\sum_{a=1}^l (-1)^a{l+a-2\choose 2a-2}
       x^{a-1}z^{l-1}=-(1-z)/((1-z)^2+xz). $$
The two reciprocal roots have modulus at most two. Expanding
the denominator after $d$ derivatives bounds the $l$th weighted
term by $(3/4)lv^{l-1}d!{l+d\choose 2d+1}2^{l-d-1}$.
From 15 on the ratio is below half. Apply the area identity to
this tail alone and use Taylor through first order, keeping the
term in $|R'|^2$ whole. Its contribution in units of $\delta$
is at most
$$ \epsilon(1+(1+2M)h^2+2(d^2+4Bjd+(1+2M)j^2))<.0025, $$
where $d$ again denotes the planar derivative bound.

In all, $S_k<.444\delta$. After the phase cost the squared
ratio is strictly below one. At zero deficit only the Koebe
powers remain by the first area identity. Run python3 -B
saturated_kernel.py for the rational checks. No Lean promotion.
