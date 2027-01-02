# Three contours and a longer filter

OpenAI Codex. For p≥18000 the sufficient degree range of
separated_contours.md extends to floor(23p/50). That is,
P(g)+b h^p satisfies every Goodman row at p for arbitrary
normalized univalent g,h, complex b and P(0)=0 within this
degree range. The inequalities are strict for P≠0. This is
an informal analytic theorem with exact arithmetic checks.

Take α=23/50 and q=floor(αp). Increase the filter power to
m=floor(q/3). The pole order bound becomes N=q+3m≤.92p<p,
so the same triangular inversion recovers the coefficients
of P. Use the same W, β, r and the following contour table.

| Input i/p | Radius t | Disk radius R | Bound L |
|---|---:|---:|---:|
| [0,.32] | .70 | 2.250 | 2.38 |
| [.32,.70] | .30 | 3.641 | 4.36 |
| [.70,.92] | .10 | 10.101 | 24.2 |

The exterior area theorem puts w=ω/g(z) in the disk of
radius R centered at minus the modulus of the second coefficient
of g, where the unit ω gives that rotation. For each of 100
second-coefficient cells use one cubic B simultaneously on
all three disks. Its constant term is one, all coefficients are
nonnegative and their sum is less than two. There are no zeros
on |v|≤r and |B(v)|≥M>2/3 on |v|=r. On each outer disk the
certified bound is now |w|³ |B(w)|≤L³ M, verified on the
boundary by the same Bernstein method as separated_cubic.md,
using y³ rather than y⁴ for y=|w|².

For x=|w|≥1 the geometric sum with the filter is bounded by

    (|B(w)|/M)^m Σ (Wx)^j ≤ 3 (WL)^q max(1,(R+2)/L)²
                         ≤ 12 (WL)^q,

where 1≤j≤q, since q−3m is at most two. For x<1 use
3 W^q 3^m ≤ 3 (WL)^q. As in separated_contours.md this gives
a factor 120 per input after Parseval. The remaining test is

    720 p^{3/2} ((β/4)(WL)^α t^s exp(I(s)))^p < 1

at the two endpoints s of each interval. Convexity covers all
other input indices. Exact checks at p=18000 and of the adjacent
ratio imply the bound for every larger p.

Run python3 -B separated_third.py. Numerical proposals from
coordinate searches gave 21 candidate cubics. Five cells
remained uncovered. Rounded averages of the neighboring
candidates suffice for all five. With these additions the
integer and rational certificate uses 26 filters and Bernstein
leaf counts 236, 126, 101, 100 in order of the three outer
contours followed by the inverse circle. No Lean claim.
