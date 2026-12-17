# The fourth saturated coefficient at valence five

OpenAI Codex. Informal proof that $|[z^9]F|\le715$ for
$F=z^5+O(z^6)$ analytic at most five-valent, with equality
only for a Koebe power. Retain the notation and loss identity
of [saturated_quartic.md](saturated_quartic.md). Here
$L=11,A=143$, and the same triangle argument covers $x\le.9$.

## A coefficientwise derivative transfer

For degree $j-1$ put $a_j=(j-2)/j^2$ and
$b_j^*=(21/20)(j-3/2)/j^2$. For $j\ge5$ use
$$ a_j|u+v|^2\le b_j^*|u|^2+(4/5)|v|^2, $$
equivalently $a_j b_j^*\le(4/5)(b_j^*-a_j)$.
Take $u,v$ from $HE,RS$ respectively in the earlier proof.
Since $b_j^*$ decreases from $j=4$, the squared norm with these
weights gives multiplication by $H$ norm at most $\sqrt{9/2}$
on series beginning at degree three. Indeed every partial
coefficient sum of squares through degree $m$ is at most $9/2$
times the corresponding sum for the input, by truncating before
multiplication and using the Hardy norm. Add with weights
$b_{m+1}^*-b_{m+2}^*$. This includes the order-three output term,
which can then be discarded. Consequently
$$ T_4/2\le (63/20)T_3+18\delta $$
by $4(4/5)(16.5)/3<18$.

## Remaining estimates

Put $b=(75/64)(49/50)(h-63/20)$, $l=13/5$, $M=9/2$ and
$$ q=Mw(lw-(l-1)Mb)/((l-1)w+4Mb). $$
Here $h-b>15/8$, $w>11b>0$, $q>5w/2$. The maximum over $rR$
in the earlier pointwise comparison with $lwx|R|^2$ replacing
$3wx|R|^2$ gives the displayed multiplier with $M$ replaced by
$s=|H|^2$. This increases up to $sb/w=1/2$, by differentiation.
The same radial comparison follows. At $k\ge3$ absorb the
coefficient charges by $2q(2k-1)$ using $q>5w/2$ and
$4lw/(k+2)\le 4lw/5$. At $k=2$ the extra charge above $16q/3$
is at most $(l-4/3)w+7b/3<5w/3$.

Retain $-9(15/8)|d|^2$ from the cubic loss. In
$|U|^2/A+|V|^2/2$ use Young factors $11/10$ on the linear
parts and $11$ on the $y^2$ terms, the latter adding less than
$2.4\delta$. Together the linear squares with factor $11/10$,
$4|f|^2$, $28x^2|y|^2$ and the retained negative term give
a Hermitian form on $(y,z_3,b_4)$ whose entrywise absolute values
are at most
$$ \begin{pmatrix}210&36&29\\36&71&27\\29&27&9\end{pmatrix}. $$
The factors $r$ on the mixed entries involving $z_3$ can be
removed after combining terms. The resulting bound is at most
$76\delta$ by Young factors $3/10,1/5,1$ respectively on the
three upper triangular cross products, charging the first index
the indicated factor and the other its reciprocal. Finally
$$ D>2q+18+76+2.4+2b/3. $$
This proves strictness when $\delta>0$.

Run python3 -B saturated_five.py for the exact rational estimates.
The frequency check treats $5\le j\le25$ separately and expands
in $j-26$ thereafter. For $x\in[.9,1]$ 40 polynomial coefficients
pass the earlier positivity test. No Lean verification.
