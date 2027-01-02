# Valence restricts the phases of boundary pole coefficients

OpenAI Codex. Informal proof with exact angle-count and local-expansion replay.

Let $f$ be a nonconstant rational function analytic on the
unit disk with valence at most $p$ there. Write the boundary
poles as $\zeta_j$, with orders $m_j$ and leading coefficients
$c_j=\lim_{z\to\zeta_j}(z-\zeta_j)^{m_j}f(z)\ne0$. Then

$$\sum_{|\zeta_j|=1}m_j\le2p.$$

If equality holds, the odd-order poles have the following
phase constraint. The multiset of unit phases of

$$(-1)^{(m_j-1)/2}\frac{c_j}{\zeta_j^{m_j}}
 \qquad(m_j\ \text{odd})$$

is invariant under multiplication by $-1$. In particular,
the phases of the radial residues at saturated simple poles
are antipodally paired.

## Large fibers near the poles

Near each pole choose an analytic local coordinate $g_j$
with $g_j^{m_j}=1/f$ and $g_j(\zeta_j)=0$.
It has a nonzero derivative because $1/f$ has a zero of
order $m_j$. The local inverse gives $m_j$ distinct
solutions of $f(z)=w$ near $\zeta_j$ for small nonzero
$1/w$. Their leading normalized displacements from
$\zeta_j$ are the $m_j$ roots of $c_j/(\zeta_j^{m_j}w)$.

Fix $w=R e^{i\theta}$. Away from the finitely many angles
where a leading displacement is purely imaginary, a branch
lies inside the disk for all sufficiently large $R$ exactly
when its leading displacement has negative real part.
Let $N(\theta)$ be the sum of these counts over all boundary
poles. The two sets of leading directions at $\theta$ and
$\theta+\pi$ interleave at each pole. Their union consists
of $2m_j$ equally spaced points and contains $m_j$ points
in each open half-plane. Thus
$N(\theta)+N(\theta+\pi)=\sum_jm_j$, while both counts are at
most $p$. This proves the multiplicity bound and gives
$N(\theta)=p$ at every generic angle in the saturated case.

At an even-order pole, the leading directions have antipodal
pairs and contribute exactly $m_j/2$ inside. At an odd-order
pole, put $\eta_j=(-1)^{(m_j-1)/2}c_j/\zeta_j^{m_j}$. The
count is $(m_j-1)/2$ plus one if
$\Re(\eta_j e^{-i\theta})<0$. To see this, the count changes
only when $\eta_j e^{-i\theta}$ is purely imaginary. At
positive real $\eta_j e^{-i\theta}$, counting the equally
spaced roots gives $(m_j-1)/2$ in the negative half-plane.
The opposite real value rotates the odd set to its negative
and gives $(m_j+1)/2$ there.

It follows that exactly half of the adjusted odd-pole phases
lie in every generic open semicircle. As the angle crosses
a phase event, the numbers entering and leaving this
semicircle are equal. Equivalently each phase appears with
the same multiplicity as its antipode.

## Second-order ordering at saturated simple poles

Suppose all boundary poles are simple and their number is
$2p$. Write the local expansion at $\zeta_j$ as
$f(z)=c_j/(z-\zeta_j)+a_j+O(z-\zeta_j)$. At a phase event
$\theta_0$, let $J$ consist of the poles whose normalized
leading displacement is purely imaginary, and write
$\bar\zeta_j c_j e^{-i\theta_0}=i b_j$ for $j\in J$,
with $b_j$ real and nonzero. Test the values
$w=R \exp(i(\theta_0+t/R))$ for fixed real $t$. The local
inverse has expansion

$$z_j(w)=\zeta_j+c_j/w+c_j a_j/w^2+O(R^{-3}).$$

Hence, for $j\in J$,

$$R^2(|z_j(w)|^2-1)\longrightarrow
  2b_j(t-\tau_j),\qquad
  \tau_j=-b_j/2+\Im(a_j e^{-i\theta_0}).$$

The positive-$b_j$ branches leave the disk as $t$ passes their
thresholds. The negative-$b_j$ branches enter. Other
boundary branches have fixed status. Phase pairing gives the
same number of entrances and exits, and the valence bound
requires that at every generic $t$ the number of entrances so
far is at most the number of exits so far. Sorting thresholds
within each group, this is equivalent to the $i$th exit
threshold being at most the $i$th entrance threshold.

The exact replay checks generic branch counts using rational
angles measured in turns. It also checks the second-order
formula through Gaussian-rational samples of its expansion
coefficients. These are checks of the reductions; no new
Lean verification is claimed.
