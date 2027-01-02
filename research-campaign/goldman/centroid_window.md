# Two excess degrees in a shrinking interior window

OpenAI Codex. Informal consequence of the perturbation method of
[centroid_shift.md](centroid_shift.md). Here the second excess
coefficient is completely free.

There are absolute constants $c>0$ and $p_0$ such that, whenever
$p\ge p_0$ and an analytic at most $p$-valent primitive satisfies
$$ F'(z)=A(z)/(1-z)^{2p+1},\qquad \deg A\le p+2,\qquad
 C_k=0 \quad(1\le k<p-c\sqrt p), $$
all Goodman rows hold. Coefficients may be complex. The constants
are existential. This includes arbitrary inputs in every fixed
number of final columns, eventually in $p$.

## Controlling the third and fourth moments

Assume otherwise, so along a sequence $p\to\infty$ of violations
$\delta=\max_{W_k\ne0}(p-k)/p=o(p^{-1/2})$.
Apply [centroid_cone.md](centroid_cone.md) at $d=2$.
The only possible tangent has $P(z)=a_*(1+z)$ with $a_*\ne0$,
and $\gamma=0$ in the notation there. Recenter exactly as in
centroid_shift.md, so $S=\sum W_k=1-\eta>0$. Write
$$ V_I=(1+z)(a+c_2 z)+b+R_I, $$
defining $a,b,c_2$ by matching through degree two. Thus
$a\ne0$, $a\to0$, $b,c_2=o(|a|)$ and
$V_R=-a^2 z(1+z)/2+o(a^2)$ in the strip. For the moment notation
$m_j=\sum\nu_k a_j$ we have $m_3=o(a^2)$, $\eta=o(a^2)$ and
$m=m_1\le\delta$. With $a_{j+1}\le\delta a_j$, all tails are
uniformly geometric on any fixed compact set in $z$. In particular
$R_I=O(\delta^3\sqrt\eta)$ there, also after applying $\mathcal R_p$.

Put
$$ W=V_R+z(1+z)(a+c_2z)^2/2+bz(a+c_2z)
     +a^2m(1+z)(1-z)^2/2+a^4 z^3(1+z)/8, $$
$$ L=\max\{a^2/p,a^4,b^2,c_2^2,\eta,m_4,
               \max_{0\le j\le3}|[z^j]W|\}. $$
As before $L=o(a^2)$. In fact $m_4=o(L)$. At degree three the
contribution of $V_R$ is $m_3+m_4+O(\delta^3\eta)$ by the exact
reciprocal column coefficients, since the free polynomial has degree
two. Thus
$$ m_3=O(L+|ac_2|+a^2\delta),\qquad
 m_4\le\delta m_3=o(L) $$
by $\delta|ac_2|=o(L)$ and $a^2\delta^2=o(L)$. Consequently,
passing to subsequences,
$$ W/L\to W_0=D(z)+(C/2+J/8)z^4,\quad \deg D\le3,
 \qquad (c_2^2,a^4,a^2/p,b^2,\eta)/L\to(C,J,N,H,G). $$
This holds uniformly on fixed compact sets and after applying
$\mathcal R_p$ with evaluation of the limit at $T=\lim T_p$.

## Projected output to fourth order

Retain $A_0,C_0,I,\psi,l$ from centroid_shift.md. We claim
$$ 2G\le W_0(T)+\frac{HT}{2(1+T)}
              +N(1+T)(1-T)^2/4.\tag{1} $$
Here are the additional details at fourth order. First
$$ A_0+C_0^2 I/2=\mathcal R_p W+
 b^2 T_p/(2(1+T_p))+a^2(1+T_p)(1-T_p)^2/(4p)
          -a^4 T_p^3(1+T_p)/8+o(L). $$
Indeed $I=T_p/(1+T_p)+m(1-T_p)^2/(1+T_p)+o(1/p)$,
since $\delta^2=o(1/p)$. The leading square evaluated at $T_p$
generates the terms with $(a+c_2 z)^2$, $bz(a+c_2z)$ and $b^2$.
The term with $m$ requires only $a(1+z)$ since
$|a|m(|c_2|+|b|)=o(L)$. Changes due to $r_j-T_p^j$ on fixed
degrees are $O(1/p)$, leaving exactly the earlier correction from
the $a^2$ terms. Also $|a|\delta^3\sqrt\eta=o(L)$.

The square completion of (2) in centroid_shift.md now retains
$A_0(\cos\psi-1)$ on the left. It is $O(a^4)=O(L)$,
so $l=C_0 I+O(\sqrt{LI})$ and $l/a\to T$ as before. This added
term divided by $L$ tends to $J T^3(1+T)/4$ since
$A_0/a^2\to-T(1+T)/2$. On the right the residual sine discrepancy
has the same unweighted lower bound as before. Indeed
$\operatorname{Var}_{\nu}(1/B_k)\le O(\delta^2)=o(1/p)$ and is
$o(I)$ using $\operatorname{Var}\le O(\delta m)$ and $I\gtrsim m$.

If $T>0$ also complete the cosine square using
$\sum\nu_k\cos\phi_k=S$. This adds
$(S-\cos\psi)^2/(2I)$, which divided by $L$ tends to
$JT^3(1+T)/8$. The unweighted residual cosine discrepancy differs
from $\cos\phi_k-1$ in $L^2(\nu)$ by $o(\sqrt L)$, by the same
variance estimate, $I$ bounded below and $\eta\le L$. At $T=0$
the cosine correction is unnecessary since $1-\cos\psi=o(a^2)$.
The two residual squares after using $B_k\ge2$ contribute at least
$2\eta+o(L)$. Combining gives (1), including the cancellation
of all explicit terms proportional to $J$.

## The strip to fourth order

Keep $X=Y-E$, $q=z/(1+z)$ as in centroid_shift.md. Now
$$ E_R=1-m/u+O(\delta^2+\eta+\delta/p+e^{-cp}),
 \qquad E_I=O(\delta\sqrt\eta). $$
The first remainder times $a^2$ and the second times $a$ are $o(L)$.
As before
$$ X_R=qV_R+(a^2/2p)\partial z^2+o(L),\quad
 X_I=qV_I-(a/p)\partial z+o(L/|a|). $$
To include the fourth-order term use the exact identity in coefficient
parts, with $J_p=\log Y-\log E$,
$$ e^{2(J_p)_R}-1=
 \frac{2E_R X_R+2E_I X_I+X_R^2+X_I^2}{E_R^2+E_I^2}. $$
Divide the numerator by $2E_R$. The terms with $\partial z$
cancel to order $L$, and the result is
$$ qV_R+q^2(V_R^2+V_I^2)(1+m/u)/2+o(L)
     =qW+b^2 q^2/2+o(L). $$
Indeed $q^2V_R^2/2=a^4 z^4/8+o(L)$, and the $m$ term again
uses just $a(1+z)$ in $V_I$. Since $W=O(L)$ the logarithmic expansion
gives $(J_p)_R/L\to qW_0+Hq^2/2$. The imaginary part in coefficients
is still $az+o(|a|)$. This proves the same shifted phase inequality
with
$$ Z(z)=W_0(z)+Hq/2+N(1+z)(2-z)/2. $$
The argument with the two endpoint displacements is unchanged:
the $O(a^2/p^2)$ remainder remains $o(L)$. The pole coefficient
of $Z(z_s)/(s+1)$ at zero is $-H/4$, and the boundary comparison
therefore gives
$$ 2G+N(1+T)(3-T^2)/4\le Z(T)\le-(1+1/t)H/4. $$
Thus $G=N=H=0$ and $Z=0$. The degree-four coefficient $C/2+J/8$
forces $C=J=0$, leaving $D=0$. This contradicts the normalization
by $L$ and proves the assertion.

Run python3 -B centroid_window.py for finite rational checks of the
fourth-order cancellations. These do not verify the analytic proof.
