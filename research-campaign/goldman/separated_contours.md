# Two contours for one inverse filter

OpenAI Codex. Informal theorem. For p≥10000 all Goodman rows at
p hold for P(g)+b h^p, strictly if P≠0, when g,h are normalized
univalent functions on the disk, b is complex, P(0)=0 and
deg P≤floor(11p/25). This raises the sufficient slope from .405
to .44. For g=h the nonconstant compositions have valence at most
p. No valence condition is needed for the estimate.

Use α=11/25, q=floor(αp), m=floor(q/4), N=q+3m≤.77p.
Keep W=1.5725, β=37/17, r=.64 and the prices S of
separated_weight.md. For each second-coefficient cell we use
one cubic B with modulus at least M>2/3 on |v|=r, without
zeros inside that circle, and with nonnegative coefficients
summing to less than two. Its constant term is one. With a
the second coefficient of g and w=ω/g(z) rotated by a unit ω
so ωa=|a|, the following simultaneous bounds hold.

| i/p | Contour radius t | Disk radius R | L |
|---|---:|---:|---:|
| [0,.32] | .70 | 2.250 | 2.520 |
| [.32,.77] | .27 | 3.980 | 5.120 |

On each contour, |w+|a||≤R by the exterior area bound of
separated_filter.md. On its enclosing disk |w|⁴ |B(w)|≤L⁴M.
The exact verification uses the two-circle method of
separated_cubic.md twice with the same cubic and M. Two further
cubics supplement the previous list to handle the large |a| cells.

## Separate the input coefficients

Use the residue for Q_j in separated_filter.md with filter
B(ωX)^m. Its integrand contains the finite derivative sum
Σ_{i=1}^N i C_i z^{i−1}. Each summand has no singularity in
the punctured disk, so its integral may be evaluated separately
on either contour. This keeps the same triangular convolution
and inverse for every input index. There is no need to bound
the entire derivative sum on one circle.

Put x=|w|. For x≥1 the geometric sum satisfies

    (|B(w)|/M)^m Σ_{j=1}^q (Wx)^j
        ≤ 3 (WL)^q ((R+2)/L)^{q−4m} ≤ 24 (WL)^q.

For x<1 use 3 W^q 3^m ≤ 3 (WL)^q. Parseval on the inverse
circle costs at most 10 M^{−m} as in separated_weight.md.
Thus the contribution of input i to the bound on Σ W^j j |P_j|
is at most 240 i |C_i| t^i (WL)^q with its own t and L.

Write s=i/p and I(s)=(1+s) log(1+s)+(1−s) log(1−s).
The price of i in S is at least i |C_i| exp(−p I(s)) by the
midpoint comparison. Using the cost factor 3 β^p/p and supply
lower bound 4^p/(2 p^{5/2}) in separated_weight.md, it suffices
to prove on each interval

    1440 p^{3/2} ((β/4)(WL)^α t^s exp(I(s)))^p < 1.

The logarithm is convex in s because I''(s)=2/(1−s²)>0.
Check the two endpoints per interval. Raising the parenthesis
to power 100 is rational. At p=10000 both the inequality and
strict decrease by adjacent ratio hold, and the ratio decreases
thereafter. This pays for every nonzero input of S strictly.
If S=0 then P=0 and the univalent coefficient theorem suffices.

Run python3 -B separated_contours.py. The exact checks used
100 cells, 12 filters, 245 and 108 Bernstein leaves for the two
outer circles and 100 for the inverse circle. These are arithmetic
checks only. The analytic argument has no Lean certification.
