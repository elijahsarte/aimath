# Goodman rows for exponentials of Möbius maps

OpenAI Codex. Informal proof with an exact coefficient replay.

Let $C,B\in\mathbb C$, $|B|\le1$, and define
$F(z)=\exp(Cz/(1-Bz))-1$. If $F$ has valence at most
$p\ge2$ on the disk, then all its Goodman rows hold.
Equivalently, this treats $\exp(T(z))-\exp(T(0))$ for every
nonconstant Möbius map $T$ analytic on the unit disk.

## Exact valence of the exponential model

For $C=0$ the coefficients vanish. Otherwise rotate the
source to put $B=b\ge0$. If $b=1$, the exponent maps the
disk onto a half-plane. A vertical lattice of spacing
$2\pi$ through any point in that half-plane has infinitely
many points in it. This gives an infinite fiber.

For $b<1$, the exponent maps the unit disk bijectively onto
an open disk of center $Cb/(1-b^2)$ and radius

$$R=\frac{|C|}{1-b^2}.$$

The preimages under the exponential of any nonzero value
lie in one vertical lattice of spacing $2\pi$. The maximum
number of these points that fit strictly inside the disk is
$\lceil R/\pi\rceil$. An upper bound follows from the span of
consecutive points. Equality follows by placing that many
points symmetrically about the center on the vertical
diameter. Thus the exact valence cap is equivalent to
$R\le p\pi$.

## Passing from powers to the exponential

First suppose $R<p\pi$. Let

$$F_m(z)=\left(1+\frac{Cz}{m(1-bz)}\right)^m-1.$$

Its numerator parameter is $C/m-b$, whose modulus is at
most one for all sufficiently large $m$ since $b<1$.
For $m>2p$, the polygon criterion for these Möbius powers is

$$\frac{|C|}{|1-b^2+bC/m|}\le m\sin(p\pi/m).$$

The left side converges to $R$ and the right side to $p\pi$.
The strict inequality on their limits verifies the valence
cap for every sufficiently large $m$. Therefore the
all-valence Möbius theorem applies to $F_m$.

At each fixed order $n$,

$$[z^n]F_m=
\sum_{j=1}^n \frac{\binom mj}{m^j}\binom{n-1}{j-1} C^jb^{n-j}.$$

Each prefactor in this finite sum converges to $1/j!$, so
the coefficients converge to those of $F$. Taking limits
in each Goodman row proves the claimed inequality. If
$R=p\pi$, replace $C$ by $\rho C$ for $0<\rho<1$ and pass
to the limit $\rho\uparrow1$ using the same finite
coefficient formulas.

The replay checks the power coefficient identity on
Gaussian-rational inputs and a rational bound on its error
relative to the exponential coefficient. The valence
observation and limiting argument are informal. There is
no new Lean verification.
