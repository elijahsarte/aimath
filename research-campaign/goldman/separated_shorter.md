# Allocating the pole budget between degree and filter

OpenAI Codex. Informal theorem. For p≥16000 the Goodman rows
hold for P(g)+b h^p whenever g,h are normalized univalent on the
disk, P(0)=0, deg P≤floor(.473p) and b is complex. They are
strict for nonzero P. As before, this is a family of at most
p-valent functions for g=h and nonconstant sum. Distinct maps
require no valence assumption for the estimate.

## Shortening the filter

In separated_radial.md the highest input index was bounded
by .94p. Retain this bound but put

    q = floor(.473p),    m = floor(.467p/3),    N=q+3m≤.94p.

Thus the same residue argument sees only P(g) through N. Use
the seven disks proved in separated_radial.md, changing the
input intervals and verifying a tighter bound on each disk.
Write R for its radius and L for the bound in |w|³ |B(w)|≤L³ M.
Use one common cubic on all seven disks for each second-coefficient
cell, with the inverse modulus condition |B|≥M>2/3 at radius .696.

| i/p | Radius t | R | L |
|---|---:|---:|---:|
| [0,.085] | .99 | 2.021 | 2.285 |
| [.085,.16] | .74 | 2.189 | 2.408 |
| [.16,.31] | .56 | 2.400 | 2.592 |
| [.31,.56] | .38 | 3.027 | 3.333 |
| [.56,.76] | .22 | 4.769 | 6.444 |
| [.76,.886] | .105 | 9.630 | 21.49 |
| [.886,.94] | .04 | 25.041 | 132.6 |

At x=|w|≥1 and W=1.44 the geometric sum with the filter is

    (|B|/M)^m Σ_{j=1}^q (Wx)^j ≤ 4 W^q L^{3m} (R+2)^{q−3m}
        ≤ 32 (W^.473 L^.467 (R+2)^.006)^p.

Indeed 3m=.467p−δ with 0≤δ<3. Rounding q down only
helps. The remaining factor ((R+2)/L)^δ is at most eight.
On the last two disks the base of this factor is below one.
It is this gain at large reciprocal radii that permits higher
degree while keeping the pole budget fixed. For x<1 use
4 W^q 3^m and L³>3.

Apply the factor 16 from Parseval in separated_four.md and
its cost and supply estimates. With β=2.25 and I as in
separated_contours.md, it suffices that

    3072 p^{3/2} ((β/4) W^.473 L^.467 (R+2)^.006 t^s exp(I(s)))^p < 1.

At all fourteen interval endpoints the base is below 1997/2000
by rational comparison of thousandth powers. Convexity of its
logarithm covers the intervals. With this rational base the
inequality holds at 16000 and decreases by its adjacent ratio
thereafter. As previously, when the weighted input vanishes,
P vanishes and the univalent coefficient bound applies.

Run python3 -B separated_shorter.py. All 200 cells passed with
2335 Bernstein leaves in total, using the unchanged contour
radius estimates and proposed coefficients of separated_radial.py.
These are exact arithmetic checks. The analysis remains informal.
