# All Goodman rows for six-valent complex Möbius powers

OpenAI Codex. Exact rational certificate with informal analytic reductions.

Let $m\ge2$, $|A|,|B|\le1$, and suppose
$F(z)=((1+Az)/(1-Bz))^m-1$ has valence at most six in the
open unit disk. Every six-valent Goodman coefficient row
holds for this family.

Use the normalized coefficient polynomials $N_j$ from
mobius_five_valent.md, with $b=|B|$, $w=|e|$ and
$d_i(m)=\binom{m-1}{i}/((i+1)(m-1)^i)$. The
constant case is immediate. For nonconstant $F$, the
higher-valence majorant bounds all target rows once the
first-row phase inequality holds:

$$N_6(w)\le\frac{143}{4}|N_1(e)|+\frac{143}{3}|N_2(e)|
+\frac{143}{4}|N_3(e)|+\frac{52}{3}|N_4(e)|
+\frac{65}{12}|N_5(e)|+|N_6(e)|.$$

The normalized weights are the ratios $D(6,j,7)/D(6,6,7)$.
Their monotonicity in the target order then extends the
bound to the subsequent rows.

For $m\ge100$, the polygon estimate with $K=132/7$ and
$q=K/100$ gives $w\le K(1-b^2)/(1-qb)$. For
$0\le i\le5$ each $d_i(m)$ lies between
$\prod_{j=0}^{i-1}(1-j/99)/(i+1)!$ and $1/(i+1)!$.
The negative-root factorization lets the certificate
bound all coefficient moduli by evaluating at the
opposite phase. For $2\le m\le99$ it instead isolates
the normalized coefficient slopes with exact Sturm
counts and uses the lower bounds on the real phase
from the exact polygon and unit-disc constraints.
Both covers start with $b\in[0,1]$ and $0\le w\le24$,
using the sharper $w\le2(m-1)$ in the finite range.

The exact replay uses the degree-independent functions
from mobius_five_valent.py. It verified 834 uniform
leaves of depth at most 19 and 11,935 finite-degree
leaves of depth at most 13. There is no Lean verification
of the six-valent statement. The unrestricted Goodman
conjecture remains open.
