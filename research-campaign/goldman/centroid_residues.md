# Arbitrary complex inputs at every fixed excess degree

OpenAI Codex. Informal proof using [centroid_one.md](centroid_one.md),
[centroid_cone.md](centroid_cone.md), [centroid_shift.md](centroid_shift.md)
and the boundary energy in [centroid_energy.md](centroid_energy.md).
The threshold is existential.

**Claim.** For each fixed integer $d\ge1$, for all sufficiently
large $p$, an analytic at most $p$-valent primitive satisfying
$$ F'=A(z)/(1-z)^{2p+1},\qquad \deg A\le p+d $$
satisfies all Goodman rows. The numerator is arbitrary complex.
This result concerns the indicated rational derivative family.
The unrestricted coefficient conjecture remains open in this work.

## Concentration and phase normalization

Assume failures as $p\to\infty$. Use the notation of centroid_one.md,
including $x=k/p$, $t_p=n/p\to t\in[1,\infty]$,
$z=z_s=(s-1)/(s+1)$, $T_p=z_{t_p}\to T$, $q=z/(1+z)$, $\sigma$,
$W_k=\nu_k e^{i\phi_k}$ and $\sum\nu_k=1$. Pass to subsequences
throughout. As in centroid_shift.md rotate so that
$S=\sum W_k>0$. By the tangent argument of centroid_cone.md
$$ \eta=1-S=o(\sigma^2),\quad
 \sum\nu_k a_{d+1}=O(\sigma^2),\quad
 \sum_{x\le1-\epsilon}\nu_k=o(\sigma^2)
 \quad\text{for every fixed }\epsilon>0. \tag{1} $$
Indeed the scaled $a_{d+1}$ measure is supported at one in the limit.
Writing $V=V_p=U-\sum W_kG_k$, the coefficient parts satisfy
$$ V_I/\sigma\to P,\quad V_R/\sigma^2\to-qP^2/2,\qquad
 f=qP=zJ\ne0,\quad P=(1+z)J. \tag{2} $$
These limits hold on fixed compact strip sets with derivatives and
after application of $\mathcal R_p$ with evaluation at $T$.
In the rotated real limit the original $\alpha P$ term has been
added, exactly as in centroid_shift.md. Here and below $R,I$
subscripts mean the real and imaginary parts of coefficients.

We need one phase estimate even when $t=1$. Write
$B_k=2t_p(t_p+1)/(t_p^2-x^2)$, $B_*=\sum\nu_k B_k$ and
$C_*=\sum W_k B_k$. Let $\psi$ be the argument of
$C_*+\mathcal R_p V$. Failure gives
$$ (\mathcal R_p V_R)\cos\psi+(\mathcal R_p V_I)\sin\psi>
 \tfrac12\sum B_k\nu_k|e^{i\phi_k}-e^{i\psi}|^2. $$
Since $B_k\ge2$, (1) and (2) force $\psi=O(\sigma)$ modulo
$2\pi$. Put $I=\sum\nu_k/B_k\to q(T)$ and $l=\sin\psi$. Completing
the sine square using $\sum\nu_k\sin\phi_k=0$ yields
$$ \frac{(l-I\mathcal R_p V_I)^2}{2I}
 \le\mathcal R_p V_R\cos\psi+I(\mathcal R_p V_I)^2/2=o(\sigma^2). $$
Hence $l/\sigma\to f(T)$. Also $B_*^{-1}\to q(T)$ by concentration
and boundedness for $t>1$, or $B_*^{-1}\le I$ for $t=1$.
As $1<|C_*+\mathcal R_p V|/B_*\le1+O(\sigma)$ we conclude
$$ \Re C_*/B_*\to1,\qquad \Im C_*/B_*=o(\sigma). \tag{3} $$

## Geometric transfer with a finite correction

Put $e=(1-x)/(1+x)$ and define
$$ G^0_k=2+(1-z)e/(1+ez)=2+(1-x)/(s+x),\qquad
 R=U-\sum W_k(G^0_k+\Delta_k), $$
where $\Delta_k=(1-z)\sum_{j=1}^{d+2}(-z)^{j-1}(a_j-e^j)$.
On the fixed strips of centroid_shift.md,
$$ R-V=o(\sigma^2/p). \tag{4} $$
Here are the estimates at both ends of the column range.

* For $e$ sufficiently small depending on the compact set,
  $|a_j-e^j|\le O(j^2e^{j-1}/p)$ as in centroid_energy.md.
  For $p-k\ge d+1$ this gives an error bounded by
  $O_d(e\,a_{d+1}/p)$ per column. For $p-k\le d$ the omitted
  powers $e^{d+3}$ need not be negligible compared with $\sigma^2$.
  In these columns **modify the definition** by taking
  $\Delta_k=G_k-G^0_k$ instead. This removes those tails exactly.
* For $e$ bounded below, $G_k-G_k^0=O(1/p)$ uniformly. Indeed in
  the normalized contour estimate of centroid_poisson.md for
  $\sum(-z)^j a_j$, expand the factor $1/(1+zy)$ to first order
  at the positive saddle $e$. The linear term integrates to its
  slope times $a_1-e=O(1/p)$. The quadratic remainder is bounded
  in the Gaussian integral by $O(1/p)$, and the distant contour
  and any crossed residue have exponential decay, as there.
  The same applies to $1/z$ since $u$ is unchanged. Each fixed
  $\Delta_k$ is $O(1/p)$ on these strips. Now use (1) and send
  the small-$e$ cutoff to zero.

With this convention the output satisfies
$$ \frac{p}{\sigma^2}(\mathcal R_p V_R-R_R(T_p))
 \to (1-T)^2\mathcal A(qP^2/2)(T)/4,\qquad
 \frac p\sigma(\mathcal R_p V_I-R_I(T_p))
 \to -(1-T)^2\mathcal A P(T)/4, \tag{5} $$
where $\mathcal A g=2g'+zg''$. Indeed for the small-$e$ columns,
(4) also holds on a fixed disk of radius larger than one. Omit the
remaining columns from $V$ and $R$ there, keeping $U$ unchanged.
The normalized limits (2) still hold on that disk by the geometric
tail bound and coefficient convergence, since the omitted columns
have total weight $o(\sigma^2)$ and bounded coefficients at each
fixed degree. Apply the first correction of centroid_energy.md.
For the remaining columns use the **exact**
$\mathcal R_p G_k=G_k^0(T_p)$ and $\Delta_k(T_p)=O(1/p)$.
Thus their contribution to the differences is $o(\sigma^2/p)$.

Define rational functions
$$ b(v)=\sum\frac{\nu_k}{v-x^2},\quad
 c(v)=\sum\frac{W_k}{v-x^2},\qquad
 B=2s(s+1)b(s^2),\quad C=2s(s+1)c(s^2). $$
At $s=t_p$ these equal $B_*,C_*$. Use $H^\#(s)=\overline{H(\bar s)}$
and put
$$ K_p(s)=\frac{(C+R)(C+R)^\#-B^2}{2(s+1)B}. $$
From failure, by replacing $\mathcal R_p V$ by $R(T_p)$ in the
squared modulus, (2), (3) and (5) give
$$ 0\le(t_p+1)K_p(t_p)+\frac{\sigma^2}p
       ((1-T)^2(1+T) f'(T)^2/4+o(1)). \tag{6} $$
Indeed the real correction is multiplied by $1+o(1)$ and the
imaginary one by $\sigma f(T)+o(\sigma)$, giving the same
differential identity as in centroid_energy.md.

## All nonexceptional residues are nonpositive

Away from $-1$, $K_p$ has only simple poles in $[-1,1]$, each of
nonpositive residue. Ignore zero weights.

* At $+x$ the residues of $B,C+R$ are $\nu_k(1+x), W_k(1+x)$,
  so the pole cancels. At $-x\ne-1$ the corresponding residues
  are $\nu_k(1-x)$ and zero for $p-k>d$, since $G^0_k$ cancels
  the pole. For $p-k\le d$ the modified convention leaves the
  residue $W_k(1-x)$ intact. Thus the residue of $K_p$ there is
  $-\nu_k/2$ or zero respectively.
* At each zero $r^2$ of $b$, $0<r<1$, the poles at $s=\pm r$
  have residues
  $$ \frac{|C(s)+R(s)|^2}{8s^2(s+1)^2 b'(s^2)}\le0. $$
  These zeros interlace the poles by strict decrease, accounting
  for every zero by degree. At zero the residue is
  $|C(0)+R(0)|^2/(4b(0))\le0$.

The order of the pole at $-1$ is at most $m=2(d+3)+2$ since the
polynomial corrections in $z$ have degree at most $d+2$, and
$b(1)$ is positive or infinite. At infinity $K_p=O(1/s)$.
Expanding each simple fraction in powers of $1/(s+1)$ through
order $m$ gives
$$ K_p(s)=\sum_{j=1}^m \frac{h_{pj}}{(s+1)^j}
 -\frac{1}{(s+1)^m}\int_{[-1,1]}\frac{d\mu_p(y)}{s-y}, $$
where each atom at $y\ne-1$ has mass
$-(1+y)^m\operatorname{Res}_y K_p\ge0$.
Let $L=\max(\sigma^2/p,\max_j|h_{pj}|,\|\mu_p\|)$.
Extract $N=\lim\sigma^2/(pL)$, $h_j=\lim h_{pj}/L$,
$\mu=\lim\mu_p/L$ weakly. These limits cannot all vanish.
Write $K$ for the displayed expression with limiting data. Then
$K_p/L\to K$ off $[-1,1]$ and
$$ \limsup(t_p+1)K_p(t_p)/L\le (t+1)K(t). \tag{7} $$
At $t=1$ use truncation of the nonnegative kernel, allowing
$-\infty$ on the right, and at infinity use the continuous limit.

## The strip inequality

In the notation $E,Y,X=Y-E$ of centroid_shift.md,
$$ E_R-(q C)_R=o(1/p),\qquad E_I-(q C)_I=o(\sigma/p). $$
Indeed $qC$ is the weighted geometric reciprocal derivative
column, using both $z$ and $1/z$. Uniformly the per-column error
is $O(1/p)$ by the preceding contour estimate or $O(e/p)$ for
small $e$, up to exponentially small strip tails. This includes
the primitive averaging since the geometric column tends to one
with derivative $O(e)$. Use concentration for the real bound and
$\sum|\Im W_k|\le\sqrt{2\eta}=o(\sigma)$ for the imaginary one.
In particular $E_I=o(\sigma)$ with derivatives. By (2), (4)
and the same strip integration rule as in centroid_energy.md,
$$ X_R=qR_R+(\sigma^2/2p)\partial(f^2)+o(\sigma^2/p),\quad
 X_I=qR_I-(\sigma/p)\partial f+o(\sigma/p). $$
The derivative terms again cancel in the difference of squared
moduli because $E_R\to1$, $X_I/\sigma\to f$. Hence
$$ YY^\#-EE^\#=
 q^2((C+R)(C+R)^\#-CC^\#)+o(\sigma^2/p). $$
On $s=iy$, $y>0$, $q C$ and $q C^\#$ are conjugates since
$q C=(s^2-1)c(s^2)$, and $qB$ is positive real tending to one.
Thus the term $q^2(B^2-CC^\#)$ is real at the endpoint. In taking
the imaginary part of the logarithm we must also account for
$EE^\#$, which there is positive real by periodicity, tending
to one. Consequently, for $J_p=\log Y-\log E$,
$$ \Im (J_p)_R(iy)/L\longrightarrow
 \frac{1+y^2}{2y}\Re K(iy). $$
Here the imaginary part before taking the logarithm is $O(L)$
and the full difference tends to zero, so the linearization has
error $o(L)$ even for a tiny scale.

Also $(J_p)_I/\sigma\to f$. The endpoint displacement calculation
of centroid_energy.md therefore gives
$$ \Re K(iy)\le -2N\Im f(z)\Im(zf'(z))/(1+y^2). \tag{8} $$
Indeed the real endpoint displacement is
$\sigma\Im f/p+o(\sigma/p)$ since $(J_p)_R=O(\sigma^2)$ before
division by $L$. The derivative of $\log E$ has imaginary part
$o(\sigma)$ at the endpoint by periodicity and the estimate on
$E_I$. The quadratic displacement error is $o(\sigma^2/p)$.

## Removing the right-hand poles

Set
$$ K_0(s)=K(s)+\mu(\{0\})/s+
 \int_{(0,1]}\frac{2s}{s^2-y^2}\frac{d\mu(y)}{(1+y)^m}. $$
The singularities on the positive ray cancel by subtracting
the value of $(1+s)^{-m}$ at $s=y$ in the simple fraction.
This gives a holomorphic function on the open right half-plane,
decaying at infinity and $o(1/|s|)$ near zero uniformly in the
closed right half-plane. Indeed the divided difference is bounded
near zero, and for the remaining terms use $|s/(s+y)|\le1$
for $y>0$ and dominated convergence after removing the atom at
zero. All added terms have zero real part on the punctured boundary.
Thus (8) yields
$$ (1+t)K(t)\le (1+t)K_0(t)\le -N H(T), $$
with $H$ from centroid_energy.md. The first inequality is strict
if $\mu([0,1])>0$, including by limits at $t=1,\infty$. The second
follows from Poisson comparison as there, using the small semicircle
barrier of centroid_one.md at zero. More explicitly subtract the
Poisson integral of the right side of (8), which is bounded and
decays at infinity. A strict gap on a boundary interval persists
at infinity after multiplication by $1+t$ by subtracting a further
continuous bump there.

Combining (6), (7) and the strict boundary energy bound forces
$N=0$, $\mu([0,1])=0$, and equality throughout. Then the boundary
real part is zero everywhere off zero. The same barrier applied
to both signs and decay imply $K=K_0=0$. Expansion at infinity
first forces all $h_j=0$ and then $\|\mu\|=0$. This contradicts
the definition of $L$.

Run python3 -B centroid_residues.py for exact finite algebra checks.
The analytic reasoning, including earlier concentration arguments,
has no formal verification.
