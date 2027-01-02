# Optimal order of the stability gap at excess one

OpenAI Codex. Informal continuation of [centroid_stability.md](centroid_stability.md).
The exponent of $p$ in the gap is sharp also at $d=1$, where the
previous example exceeds the permitted numerator degree.

For large $p$ set $a=p^{-4}$, $m=-3pa^2$, $h=a^2/2$, and put
$$ H_0=1+m/u+h/u^2,\quad
 H=H_0+iaz-a^2z^2/2-3a^2z/p,\qquad F=u^pH/p,\quad u=z/(1-z)^2. $$
The $z^2$ terms cancel in $H$, so this Laurent polynomial has
degrees from $-2$ to $1$. As
$$ (1-z)^{2p+1}F'=z^{p-1}((1+z)H+z(1-z)H'/p), $$
the derivative numerator is polynomial of degree at most $p+1$.

## Boundary valence

Use $s=(1+z)/(1-z)$ in the right half-plane. Along its boundary
write $s=i\tan v$, $-\pi/2<v<\pi/2$. Then $z=-e^{-2iv}$ and
$u=-1/(4\cos^2 v)$. In the branch near one,
$$ \log H=m/u+h/u^2+iaz-3a^2z/p+O(pa^3). $$
This estimate holds with two derivatives uniformly, by expansion
on a fixed complex neighborhood of the real $v$-axis. All terms
and errors have period $\pi$. The log radius of $F$, up to a
constant, is $B(v)=-2p\log\cos v+A(v)$ with $A=\Re\log H$.
It is strictly convex since $A''=O(a)$, and tends to infinity at
both ends. Write $\Psi(v)=\Im\log H$ for its varying phase.

Take any two arguments $v_\pm=c\pm d$, $0<d<\pi/2$, at equal
radius. For $B_0(v)=-2p\log\cos v$,
$$ |B_0(c+d)-B_0(c-d)|\ge4pd|c| $$
by evenness and $B_0''\ge2p$. Since $\sup|A'|\le(2+o(1))a$,
we have $|c|\le(1+o(1))a/p$. The phase difference is
$$ \Psi(v_+)-\Psi(v_-)=
 2\sin(2d)\big(a\sin(2c)-3a^2\cos(2c)/p+O(pa^3)\big)<0. $$
Indeed the error difference is $O(pa^3\sin(2d))$ by periodicity,
the derivative bound and comparison with the shorter arc.
The negative sign follows uniformly since $p^2a\to0$.

Here are details connecting this sign to valence. At zero the
number of preimages with multiplicity in the disk is $p$ since
$z^2H$ is a perturbation of $z^2$ on the unit circle and $z^{p-2}$
supplies the rest. For a generic finite value $w$, count the
change in that number by the argument principle applied to
$1-w/F$ on a large right half-disk. The large semicircle maps
near one. The straight boundary is traversed with decreasing $v$.
A crossing of the negative real ray requires $|F|<|w|$ and
$\Psi=\arg w-p\pi$ modulo $2\pi$. If the radius interval exists
it runs from $v_+$ to $v_-$ in traversal order. Its phase starts
lower than it ends. For each lifted level the number of upward
crossings therefore dominates the number of downward crossings.
An upward crossing of this phase gives an upward crossing of the
negative ray by $1-w/F$, contributing minus one to the winding.
Thus the winding is nonpositive. Generic values suffice by local
persistence of zeros counted with multiplicity. More explicitly
one can avoid the boundary image, minimum radius, and critical
phase values, since the periodic analytic phase is nonconstant
and has only finitely many critical values. Hence $F$ is at most
$p$-valent.

## Exact input and deficit

The inputs agree with those of $F_0=u^pH_0/p$ since the added
terms start beyond degree $p$. Only $k=p,p-1,p-2$ can occur.
Before converting to $W_k$, the respective coefficients multiplied
by $p$ are
$$ 1+(2p-2)m+\binom{2p-3}{2}h,\quad m+(2p-4)h,\quad h. $$
Their signs are $+,-,+$, so all $W_k$ are positive there.
Their sum is one by substitution. Since $F_0$ is polynomial in
$u$ of degree at most $p$, it is the reciprocal comparison with
these inputs. Indeed the first $p$ nonconstant coefficients
determine such a polynomial up to a constant by triangularity.
In particular $F_0$ attains its full budget in every row.

At $n=2p$ put $r=p/(3p-1)$, $v=r(p-1)/(3p-2)$, and
$$ R=[z^{2p}]F_0/[z^{2p}](u^p/p)=1+O(pa^2) $$
by the bounded binomial ratios for $u^{p-1}$ and $u^{p-2}$.
Thus the deficit is
$$ 4(R-|R+iar-a^2v/2-3a^2r/p|)
  =4a^2(3r/p+(v-r^2)/2)+O(pa^4)
  \sim104a^2/(27p). $$
In the $d=1$ scale of centroid_stability.md the positive tail
$\sum |W_k|a_2$ equals $(p-2)h/p$, giving $\delta\gtrsim a^2$.
Also $\delta=O(a^2)$ since the correction $V_p$ from $F-F_0$
has imaginary coefficients $O(a)$ and real coefficients $O(a^2)$,
and the omitted degree-two column in $D_p$ contributes $O(a^2)$.
This proves sharpness of the $1/p$ order.

Run python3 -B centroid_winding.py for finite exact checks.
The boundary winding proof is informal.
