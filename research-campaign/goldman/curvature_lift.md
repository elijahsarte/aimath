# A sharp curvature threshold for degree-p polynomial models

OpenAI Codex. Informal proof using [branch_lift.md](branch_lift.md).
For nonconstant analytic $F$ on the unit disk, write
$$ K(r)=\frac1{2\pi}\int_0^{2\pi}
  \left|\Re\left(1+\frac{zF''(z)}{F'(z)}\right)\right|\,d\theta,
 \qquad z=r e^{i\theta}, $$
at regular radii where $F'$ does not vanish on the circle.

**Theorem.** If $K(r)<p+1$ on regular circles with $r\uparrow1$, then $F=P(\phi)$ with $\phi$ normalized univalent and
$\deg P\le p$. In particular the function is at most $p$-valent
and all Goodman rows already proved for this polynomial-lift
class apply. No valence assumption is needed in the criterion.
For $p\ge2$ the strict threshold cannot be increased even if
$p$-valence is assumed in advance.

## One projection suffices

First suppose that on an exhaustion of regular circles there is
a direction $\alpha$ (allowed to vary with the circle) such that
$$ h(\theta)=\Re(e^{-i\alpha}F(r e^{i\theta})) $$
has exactly $2m$ critical points, all simple, with $m\le p$.
For a fixed circle assume initially that their values are distinct.
Choose the center $a=Ae^{i\alpha}$ with $A$ large. Then
$$ \frac{A^2-|F-a|^2}{2A}=h-\frac{|F|^2}{2A} $$
converges with two derivatives, preserving the simple extrema
and their distinct values. The circle restriction of $|F-a|$
therefore has $m$ local minima. The translated function has no
zeros on the entire closed disk. The total angular variation of
$\arg(F-a)$ tends to zero by
$|\partial_\theta\arg(F-a)|\le r|F'|/(A-|F|)$.
Each nontrivial arc costs at most one turn in branch_lift.md and
disjoint arcs contain distinct minima. Thus the construction
requires at most $m$ turns and gives a degree at most $p$ model.

To split coincident critical values perturb $F$ to $F+\epsilon b z$
with real $\epsilon$ small. At each tracked critical point the
derivative of the critical value at zero equals
$\Re(e^{-i\alpha}b r e^{i\theta})$, since its angular derivative
vanishes. Choose $b$ outside the finitely many real lines where
one of these differences vanishes. Then for sufficiently small
nonzero perturbations the projection has distinct critical values
and the circle stays regular. This works because the strip
criterion does not require prior valence. On an exhaustion choose
perturbations tending to zero. Normalizing the univalent maps for
the rescaled disks and taking a convergent subsequence as in
strip_lift.md proves the projection criterion.

## Averaging

On a regular circle, choose a lift $\gamma$ of the tangent
argument $\arg(izF'(z))$. Then
$\gamma'=\Re(1+zF''/F')$ and its total increment is $2\pi w$
where $w=1+\#\{F'=0\text{ inside}\}$ counted with multiplicity.
Thus $\gamma'$ is real analytic and not identically zero. For
almost every $\alpha$ the projection critical points are simple,
namely the solutions of
$\gamma=\alpha+\pi/2\bmod\pi$ avoiding the finitely many critical
values. Integrating on intervals where $\gamma$ is monotone gives
$$ \frac1\pi\int_0^\pi 2m(\alpha)\,d\alpha=
      \frac1\pi\int_0^{2\pi}|\gamma'|\,d\theta=2K(r). $$
If $K(r)<p+1$, the integer $m$ is at most $p$ in some regular
direction. This gives the theorem.

Equivalently, if there are $p-1$ critical points in the entire
disk counting multiplicity, it suffices that the total clockwise
turn of the tangent be less than $\pi$ along a sequence tending
to the boundary. Indeed then $w=p$ eventually, and
$K(r)=p+\pi^{-1}\int(-\gamma')_+\,d\theta$. More generally,
for almost every direction the excess $m(\alpha)-w$ counts the
clockwise tangent crossings of its perpendicular line direction.

## Sharpness even among at most p-valent functions

For $p\ge2$ take
$$ F(z)=z+a z^{p+1},\qquad \frac1{p+1}<a<\frac p{p+1}. $$
The derivative has $p$ distinct zeros inside the disk. A polynomial
lift of degree at most $p$ has at most $p-1$ such zeros by the
chain rule. Yet $F$ is at most $p$-valent. For every target,
the roots of $z^{p+1}+z/a-\mathrm{target}/a$ have $p$th power
sum $-p/a$ by Newton's identities. This has modulus greater than
$p+1$, impossible if all roots are in the disk. Finally on circles
enclosing the derivative zeros,
$$ \Re(1+zF''/F')=1+p\,\Re\frac{(p+1)a z^p}{1+(p+1)a z^p}>0. $$
Hence $K(r)=p+1$ there. This sharpness example concerns the
polynomial-model criterion. Its only possible nonzero Goodman
output is at $p+1$, which satisfies the bound directly.

Run python3 -B curvature_lift.py for exact arithmetic checks.
No Lean verification of the analytic arguments.
