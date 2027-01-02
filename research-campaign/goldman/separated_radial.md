# Two-radius estimate for the exterior univalent map

OpenAI Codex. Informal theorem. For arbitrary normalized univalent
maps g and h of the disk, b complex, P(0)=0 and deg P≤floor(.47p),
the function P(g)+b h^p satisfies every Goodman row at p≥34000.
All rows are strict when P≠0. The estimate uses no valence
assumption on this sum. For g=h the nonconstant functions are
automatically at most p-valent.

## Use the omitted-value constraint at a second point

Let a be the second coefficient of g and F(Z)=1/g(1/Z)+a.
Then F is univalent on |Z|>1 with expansion Z+Σ b_j Z^{−j}.
For every 0<v<1 and unit η,

    |F(η/v)| ≤ 2/v.

Indeed vF(Z/v) is normalized exterior univalent, with no
constant term. Its image on |Z|>1 omits c=vF(η/v) by
injectivity. Thus 1/(vF(1/(vz))−c) extends to a normalized
univalent function of the disk with second coefficient c,
so |c|≤2.

Now for 0<t<v<1 and 0≤l≤1, subtract l F(η/v) from F(η/t)
and use the area bound Σ j|b_j|²≤1. Cauchy-Schwarz gives

    |F(η/t)| ≤ 1/t+l/v+sqrt(Σ (t^j−l v^j)²/j).

At t=.74 use v=.96 and l=.25. The sum through 300 plus
v^602/(301(1−v²)) bounds the radicand since |t^j−l v^j|≤v^j.
This gives 2.189 in place of 2.242. At t=.99 use the omitted
value estimate directly, and on the remaining five contours
use the previous area bound.

## Contour table

| Input i/p | Radius t | Disk radius R | Bound L |
|---|---:|---:|---:|
| [0,.10] | .99 | 2.021 | 2.31 |
| [.10,.22] | .74 | 2.189 | 2.44 |
| [.22,.38] | .56 | 2.400 | 2.745 |
| [.38,.60] | .38 | 3.027 | 3.565 |
| [.60,.77] | .22 | 4.769 | 6.72 |
| [.77,.88] | .105 | 9.630 | 22 |
| [.88,.94] | .04 | 25.041 | 134 |

Apply separated_four.md with α=.47, q=floor(αp), m=floor(q/3),
N=q+3m≤.94p, keeping u=.8, W=1.44, β=2.25, r=.696. The
disk of radius R centered at minus the modulus of a contains
the rotated reciprocal map on each contour by the bounds above.
As before, certify a common cubic on the seven disks and the
inverse circle per cell. The geometric and inverse factors are
still each at most 16, so the test with prefactor 1536 p^{3/2}
applies unchanged on the fourteen interval endpoints.

Run python3 -B separated_radial.py. Exact arithmetic passed the
fourteen endpoint tests and all 100 cells. The Bernstein leaf
counts were 157, 163, 152, 140, 100, 100 and 100 on the outer
circles and 100 on the inverse circle. These checks do not
formalize the analytic argument in Lean.
