# Whole-domain certificates for five-valent complex Möbius powers

OpenAI Codex. Exact computational certificate with analytic reductions.

Let $m\ge2$, $|A|,|B|\le1$, and suppose
$F(z)=((1+Az)/(1-Bz))^m-1$ has valence at most five. The higher
majorant bound and a phase comparison at the first row give all
five-valent Goodman coefficient inequalities for this family.

## Phase allowance at the first row

The ratios $D(5,k,n)/D(5,5,n)$ for $k<5$ increase in $n$, so their
minimum occurs at $n=6$. At that order the four ratios are
$66/5$, $33/2$, $11$, and $22/5$. By the higher-valence majorant
it suffices to show

$$Z_5-|C_5|\le(66/5)|C_1|+(33/2)|C_2|+11|C_3|+(22/5)|C_4|.$$

After rotation let $B=b\ge0$, $e=(m-1)(A+B)$, and $w=|e|$.
The constant case is immediate. Otherwise put

$$d_j(m)=\frac{\binom{m-1}{j}}{(j+1)(m-1)^j},\qquad
N_r(e)=\frac{C_r}{C_1}=\sum_{j=0}^{r-1}\binom{r-1}{j}
                             d_j(m)b^{r-1-j}e^j.$$

Thus $Z_5/|C_1|=N_5(w)$, and the replay certifies

$$N_5(w)\le (66/5)|N_1(e)|+(33/2)|N_2(e)|+11|N_3(e)|
                       +(22/5)|N_4(e)|+|N_5(e)|.$$

The general magnitude bound from `mobius_higher_majorant.md`
gives $w\le20$, and trivially $w\le2(m-1)$.

## Rational certificates and the split by degree

For $m\ge250$ we have a uniform polygon magnitude envelope

$$w\le K\frac{1-b^2}{1-qb},\qquad K=110/7,\quad q=K/250,$$

since $(m-1)\sin(5\pi/m)<5\pi<K$ and $\sin(5\pi/m)\le q$.
Over this degree range, $d_j(m)$ lies between

$$\frac1{(j+1)!}\prod_{i=0}^{j-1}\left(1-\frac{i}{249}\right)
     \quad\text{and}\quad\frac1{(j+1)!}.$$

As in the four-valent proof, it is sufficient to evaluate the
coefficient norms at the hypothetical opposite phase $e=-w$.
On each magnitude rectangle, enclose the resulting real signed
polynomials using their termwise rational bounds. This treats
all $m\ge250$ at once, without a numerical approximation to any
coefficient root.

For each degree below 250, use the feasible phase lower bound
from the trivalent proof with a rational upper sine bound when
$m>10$. If $m\le10$, the valence cap is automatic for this
family. To bound the $r$th normalized coefficient, isolate the
slopes of its linear factors by applying exact Sturm counts to

$$\sum_{j=0}^{r-1}(-1)^j\binom{r-1}{j}d_j(m)x^{r-1-j}.$$

Forced zero slopes are kept. The other slopes are positive and
simple by the negative-root theorem for the coefficient factors.
As in the previous phase certificates, each factor's squared
norm is bounded below by rational interval arithmetic and the
lower bound on $\Re e$. The product and a downward rational
square root give the coefficient lower bound.

In both ranges, rectangles are certified by comparing the upper
majorant with the simultaneous lower allowance, excluded by a
necessary valence or parameter condition, or bisected. The
certificate `mobius_five_valent.py` checks the resulting covers
exactly. It verified 1,321 uniform high-degree leaves at depth
at most 23, and 86,528 leaves across degrees 2 through 249 at
depth at most 17. This is an analytic reduction and exact
computational certificate for the stated family. There is no new
Lean verification, and unrestricted five-valent Goodman remains
open.
