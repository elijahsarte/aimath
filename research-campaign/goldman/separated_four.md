# Four contours with interpolated cubic filters

OpenAI Codex. The all-row conclusion of separated_third.md
extends to deg P≤floor(93p/200) at p≥34000. The same hypotheses
apply to P(g)+b h^p, with strict inequalities for nonzero P.
This is an informal proof with exact arithmetic checks.

Keep m=floor(q/3), where q=floor(αp) and α=93/200. Then
N=q+3m≤.93p<p. Use the tilted cost of separated_weight.md
with u=.8, W=1.44, β=2.25. The circular inversion estimate
now takes r=.696, so rW>1 and 1/sqrt(1−(rW)^{−2})<16.

| Input i/p | Radius t | Disk radius R | Bound L |
|---|---:|---:|---:|
| [0,.28] | .74 | 2.242 | 2.389 |
| [.28,.58] | .40 | 2.918 | 3.46 |
| [.58,.765] | .25 | 4.255 | 5.60 |
| [.765,.93] | .08 | 12.581 | 36.2 |

Use one cubic for all four contours in each second-coefficient
cell. Propose the three nonconstant coefficients by interpolating
between adjacent entries of the table in separated_four.py at
the cell center and rounding to millionths. Begin with 100
cells and bisect whenever a check fails. The interpolation only
chooses the cubic. For the proof, verify all bounds directly
on the enclosing disk enlarged by the half-width, including
the bound |w|³ |B(w)|≤L³ M, and on the inverse circle for the
same M>2/3 as in separated_third.md.

The geometric factor is now W/(W−1)<4. Since q−3m≤2,
max(1,(R+2)/L)²<4 and L³>3, the filtered sum of powers is
at most 16 (WL)^q in all four cases. Together with the
inversion factor 16 and cost-to-supply ratio, it suffices
as in separated_contours.md that

    1536 p^{3/2} ((β/4)(WL)^α t^s exp(I(s)))^p < 1.

Convexity in the logarithm again leaves only the interval
endpoints s to be checked. The quantity in parentheses to
power 200 is rational. The checks at p=34000 and of the
adjacent ratios cover all larger integers.

Run python3 -B separated_four.py. The final partition has
117 cells and the Bernstein leaf counts are 363, 168, 122,
128 and 117 in order of the four outer circles and the
inverse circle. No Lean claim.
