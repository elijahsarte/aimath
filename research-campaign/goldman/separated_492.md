# Adaptive contour choice and the exact hit probability

OpenAI Codex. Informal theorem with exact finite checks. Let g,h
be normalized univalent disk maps, b complex and P(0)=0. Then
P(g)+b h^p satisfies all Goodman rows if deg P≤floor(.492p) and
p≥31000. Every row is strict when P is nonzero. Valence of the
sum need not be assumed.

## Sharpen one of the two omitted-value estimates

Use the notation of separated_strip.md. Keep the square root
from oddifying F at the omitted point A. Use the tangent line
only for tF at tD. Thus

    Re(A²−D²) ≤ 4 sqrt((4−A²)/3) + 16/(3t²) − |D|².

Since Re(D²)=|D|²−2(Im D)², this gives

    (Im D)² ≤ 8/(3t²) − A²/2 + 2 sqrt((4−A²)/3).

The right side decreases for A in [0,2]. Evaluate at the left
endpoint of each cell with a rational upper enclosure of the
square root. Inflate the disk around the midpoint as before.

Take q=floor(.492p), m=floor(q/4), N=q+4m≤.984p. Use the
inversion and residue construction in separated_491.md with
the eighteen input intervals in separated_492.py. The columns
of each row are the contour radius t, the bound R on |D|, the
quartic price L, and the nonnegative weight for the third
exterior polynomial in separated_sixteen.md. On the third
interval, .090≤i/p≤.133, use t=.80 if the cell midpoint is
below 1.57 and t=.83 otherwise. Either contour price is valid
on the whole input interval. Only a single verified quartic is
used per cell, so the upper triangular inverse is unchanged.

## Better constants in the stopped walk

With a=1/β as in separated_stopping.md, the probability Hₖ
of ever hitting k satisfies H₀=1, H₁=1−a and

    Hₖ=(1−a)Hₖ₋₁+aHₖ₋₂.

Induction gives Hₖ=(1+a(−a)^k)/(1+a). Thus for n≥5 the
sum of the v(n,j) equals H₂ₙ≤(1+a¹¹)/(1+a)<.712.
Using the same Fourier bound on their maximum gives

    ‖v(n,·)‖₂ ≤ .96 n^(−1/4).

For x=|w|≥2, the Euclidean norm of the powers (Wx)^j from
j=1 to q is below 1.11 (Wx)^q by a geometric sum. Hence

    ‖((Wx)^j)‖₂ (|B(w)|/M)^m ≤ 1.11 · 5.25 (WL)^q

because x⁴|B(w)|≤L⁴ M, q−4m≤3 and (R+2)³<5.25 L³.
For 1≤x<2 use the geometric factor 2 and x/L<1. For x<1
use the previous 2 W^q 4^m bound. Both are at most 2(WL)^q.

Combining these two improvements with the supply bound in
separated_stopping.md lowers the sufficient price test to

    12 p^(5/4) (.9995)^p < 1.

The fourth power is below one at p=31000 with decreasing
adjacent ratio. The same endpoint comparison, convexity and
strictness argument of separated_491.md now apply.

Run python3 -B separated_492.py. Exact Python checks include
80 hitting identities, 38 endpoint comparisons including the
alternate contour, 154 cells and 4919 Bernstein leaves. The
51 proposal knots include extra values near 1.936, where an
earlier attempt failed on t=.67. An exploratory trial keeping
t=.80 throughout and ending that interval at .152 failed near
1.60. No numerical optimization outputs are assumed correct.
No new Lean theorem.
