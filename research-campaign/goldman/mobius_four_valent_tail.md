# Exact certificates closing the four-valent complex Möbius family

OpenAI Codex. Exact computational certificate with analytic reductions.

Let $m\ge2$, $|A|,|B|\le1$, and suppose the complex Möbius power
$F(z)=((1+Az)/(1-Bz))^m-1$ has valence at most four. Then all its
four-valent Goodman coefficient inequalities hold. The fifth row
is proved in `mobius_four_valent_first.md`. We certify all later
rows here.

## Reduce all later rows to one phase comparison

The higher-valence majorant gives $|C_n|\le D(4,4,n)Z_4$. At
$n=6$ the ratios of the first three weights to the fourth are
$8$, $35/4$, and $40/9$. They increase with $n$. It suffices that

$$Z_4-|C_4|\le8|C_1|+(35/4)|C_2|+(40/9)|C_3|.$$

As before assume $C_1\ne0$, rotate to $B=b\ge0$, set
$e=(m-1)(A+B)$ and $w=|e|$. Put
$\alpha=(m-2)/(6(m-1))$ and
$\kappa=(m-2)(m-3)/(24(m-1)^2)$. The normalized majorant is

$$Z_4/|C_1|=b^3+(3/2)b^2w+3\alpha bw^2+\kappa w^3.$$

The replay compares its upper bound with eight plus the indicated
weighted lower bounds for $|C_2/C_1|$, $|C_3/C_1|$, and
$|C_4/C_1|$. The last norm is moved to the right-hand side of the
phase comparison. Each box lies in $0\le b\le1$ and
$0\le w\le\min(14,2(m-1))$ by the fifth-row result.

## All degrees at least 32

For $m\ge32$, the valence ratio is at most
$\sin(4\pi/m)<2/5$. Hence

$$w\le\frac{88}{7}\frac{1-b^2}{1-(2/5)b},$$

using $(m-1)\sin(4\pi/m)\le4\pi<88/7$. The parameters satisfy

$$\frac{30}{31\cdot6}\le\alpha\le\frac16,\qquad
  \frac{30\cdot29}{24\cdot31^2}\le\kappa\le\frac1{24}.$$

For fixed $b,w$, the phase comparison is hardest when the
coefficient norms are smallest. By the negative-root phase
reduction they decrease when replacing $e$ by $-w$, whether or
not this comparison phase is attainable. At that phase the three
normalized coefficients are the real polynomials

$$b-w/2,\qquad b^2-bw+\alpha w^2,\qquad
  b^3-(3/2)b^2w+3\alpha bw^2-\kappa w^3.$$

On each rational box, bound the signed terms separately using
the endpoints of $b,w,\alpha,\kappa$. An interval separated from
zero gives the smaller endpoint modulus as a lower bound, and
an interval containing zero gives the bound zero. The replay
discards a box when its lower bound on $w$ exceeds the magnitude
cap on the box. It certifies the comparison on every remaining
box, or bisects. The entire continuous coefficient range above
is covered in 278 leaves at maximum depth 14.

## Degrees from two through 31

For each remaining integer degree, use the feasible lower bound
for $\Re e$ from the trivalent finite-degree certificate, with
$q$ a rational upper bound for $\sin(4\pi/m)$ when $m>8$. For
$m\le8$, the degree and polygon geometry already ensure the
valence cap. The second through fourth coefficients have positive
linear-factor slopes. For $C_2/C_1$ the slope is $1/2$, for
$C_3/C_1$ the slopes are $(1\pm\sqrt{1-4\alpha})/2$, and for
$C_4/C_1$ they are the three roots of

$$x^3-\frac32 x^2+3\alpha x-\kappa.$$

Forced zero slopes are included at small $m$. The existence of
the remaining positive simple slopes follows from the
negative-root factorization. The replay also verifies and
isolates those roots by exact Sturm sequences on $[0,2]$, then
encloses each factor using
$|b+\lambda e|^2=b^2+\lambda^2w^2+2b\lambda\Re e$. All comparisons
and downward square-root bounds are rational. The result is a
whole-domain certificate across the 30 degrees, with 1,847
leaves and maximum depth 12.

`mobius_four_valent_tail.py` implements both certificates. No
new Lean verification is claimed. This closes the stated
Möbius-power family at valence four. The unrestricted conjecture
remains open.
