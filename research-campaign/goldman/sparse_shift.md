# A sufficient threshold for shifted sparse polynomials

Let $N>p\ge1$ and

$$f(z)=z^p-a z^N=z^p(1-a z^{N-p}).$$

If $|a|\le p/N$, then $f$ is $p$-valently starlike, hence
$p$-valent in the open unit disk. This sufficient bound is not
asserted sharp. It recovers the exact sparse threshold for $p=1$
from `sparse_valence.md` and gives a criterion for $p>1$.

For $z\ne0$ put $q=a z^{N-p}$ and $d=N-p$. Then

$$\frac{zf'(z)}{f(z)}=p-d\frac q{1-q}.$$

For $r=|q|<1$ and $c=\Re(q)/r$ (with $r=0$ immediate),

$$\frac r{1-r}-\Re\frac q{1-q}
 =\frac{r(1+r)(1-c)}{(1-r)(1-2rc+r^2)}\ge0.$$

Thus

$$\Re\frac{zf'(z)}{f(z)}\ge p-\frac{(N-p)r}{1-r}
 =\frac{p-Nr}{1-r}>0,$$

because $r=|a||z|^{N-p}<p/N$. The classical multivalent
starlikeness criterion applies; see Nunokawa,
[On Certain Multivalently Starlike Functions](https://projecteuclid.org/journals/tsukuba-journal-of-mathematics/volume-14/issue-2/On-certain-multivalently-starlike-functions/10.21099/tkbjm/1496161452.pdf).
That analytic criterion is external to the exact replay and is not
Lean-certified here.

`python3 -X utf8 research-campaign/goldman/sparse_shift.py` checks the
upper polar inequality after clearing positive denominators on 13,370
rational points in the unit disk and checks the simplified threshold
expression on exact rational parameter grids. These are regression
checks, not a formal proof of the analytic criterion.
