# Sharpness of the shifted sparse threshold

For $N>p\ge1$, the exact $p$-valence threshold of

$$f_a(z)=z^p-a z^N$$

on the open unit disk is $|a|=p/N$. The lower side follows from the
multivalent starlikeness estimate in `sparse_shift.md`. Here is an
informal proof that every $|a|>p/N$ fails $p$-valence.

It suffices to take $a>p/N$ real positive, since rotating the source
removes the phase of $a$. Put $d=N-p$ and

$$r=\left(\frac{p}{aN}\right)^{1/d}<1.$$

With $z=rx$, the critical fiber through $z=r$ becomes

$$P(x)=d,\qquad P(x)=N x^p-px^N,$$

because $a r^d=p/N$. The point $x=1$ is a double root of $P(x)-d$.

First suppose $\gcd(p,N)=1$. On $|x|=1$,

$$|P(x)|=|Nx^p-px^N|\ge N-p=d.$$

Thus for each real $y$ with $0<y<d$, Rouché's theorem applied to
$P-y$ and $P$ gives exactly $p$ roots in $|x|<1$: $P$ has a zero of
order $p$ at zero and its other zeros have modulus
$(N/p)^{1/d}>1$. On the unit circle, $P(x)=d$ forces equality in the
reverse triangle bound, hence $x^p=x^N=1$. Coprimality makes $x=1$
the only boundary root. Since

$$P''(1)=-Np(N-p)\ne0,$$

the two roots near $1$ for $y=d-\epsilon$ split to opposite sides of
the unit circle, with expansions

$$x=1\pm\sqrt{\frac{2\epsilon}{Np(N-p)}}+O(\epsilon).$$

Exactly one of these $p$ roots lies inside. The remaining $p-1$ roots
therefore converge to $p-1$ roots of $P(x)-d$ strictly inside the unit
disk. They are simple: any multiple root must satisfy $x^{N-p}=1$,
and the common-root condition with $P(x)=d$ again forces $x=1$.

For general $g=\gcd(p,N)$, write $p=gp_0$, $N=gN_0$. Then

$$P_{p,N}(x)-d=g\bigl(P_{p_0,N_0}(x^g)-(N_0-p_0)\bigr).$$

The coprime case supplies $p_0-1$ simple roots strictly inside the
unit disk. Each has $g$ distinct lifts. The reduced double root at
$1$ lifts to $g$ distinct double roots on the unit circle. Hence, in
every radius $R>1$ contains these $p-g$ interior simple roots and
$g$ double roots formerly on the unit circle. Aside from the
designated point
$1$, this gives $(p-g)+(g-1)=p-1$ further distinct root locations,
all in $|x|\le1$ and hence in every $|x|<R$ for $R>1$. Counting
multiplicity gives at least $p+g$ roots in that radius.

To convert multiplicity to distinct preimages, perturb the target
slightly. Each of the $g$ double critical roots splits into two
distinct nearby roots, while the $p-g$ interior simple roots persist.
All remain inside $|x|<R$ for a sufficiently small perturbation.
This gives $p+g>p$ distinct roots in that radius. Taking $R=1/r>1$
maps them to distinct preimages in the original unit disk. Thus
$f_a$ is not $p$-valent whenever $|a|>p/N$.

The coefficient quotient has the exact form

$$\frac{P(x)-d}{(x-1)^2}
 =-d\sum_{j=0}^{p-1}(j+1)x^j
  -p\sum_{j=p}^{N-2}(N-j-1)x^j.$$

For $N=p+1$ the second sum is empty. `sparse_critical_winding.py`
checks this identity by exact integer division before its winding tests.

The argument uses Rouché's theorem, local root continuity and the
standard definition of valence. It is an informal analytic proof,
not a Lean certification. The finite rational winding replay and its
tested range are recorded in `progress.md` after it passes.
