# A polynomial model from two modulus extrema

OpenAI Codex. Informal reduction for arbitrary inputs and finite $p$.
Let $F$ be a nonconstant analytic at most $p$-valent function in
the unit disk. Suppose there are radii $r\uparrow1$ and centers
$a_r\in\mathbb C$ such that on $|z|=r$,

* $F-a_r$ and $F'$ do not vanish,
* $|F-a_r|$ has exactly two stationary points, both nondegenerate.

Then $F=P(\phi)$ for a polynomial of degree at most $p$ and a
normalized univalent $\phi$. In particular this gives the Goodman
rows $n=p+1,p+2$ for all $p$, also $n=p+3$ for $p\ge79$ and
$n=p+1+h$ whenever $h\ge1$ and $p\ge288h$, using the previous
informal polynomial-lift results [singleton_paths.md](singleton_paths.md),
[pair_paths.md](pair_paths.md) and [log_paths.md](log_paths.md).
This does not assert every $p$-valent function has such a model.

## Width of the missing sheets

Work on one such closed disk, and write $f=F-a_r$. Let $k$ count
its zeros in the disk with multiplicity, $q=p-k\ge0$. Let $m,M$
be its boundary minimum and maximum moduli. For $m<R<M$ the
sublevel on the positively oriented circle consists of one arc.
Write $u(R),v(R)$ for the initial and terminal phases in a
continuous lift along the arc, chosen to coincide at the minimum
as $R\downarrow m$. Then $v-u\to2\pi k$ as $R\uparrow M$.
The boundary count from [root_winding.md](root_winding.md) now
has $k$ in place of 1:
$$ N_f(Re^{i\beta})= k+
 \lfloor(u-\beta)/(2\pi)\rfloor-\lfloor(v-\beta)/(2\pi)\rfloor $$
for targets away from the boundary image. Consequently
$$ 0<v(R)+2\pi q-u(R)<2\pi p. $$
Indeed the mean count lies in $[0,p]$. Mean zero is impossible
because interior values attain this modulus by connectedness and
openness. Mean $p$ would give count $p$ off the two endpoint
angles. At an endpoint take a small disk of target values reached
by a local inverse at the boundary point. For angles approaching
the endpoint on the same radius with count $p$, the inverse could
lie inside. To see the required exterior preimage, observe that
the boundary crosses the modulus circle transversely there
because its radial derivative along the boundary is nonzero.
Thus on one side of the endpoint the local inverse lies **outside**
the smaller source disk, still in the unit disk, contradicting
$p$-valence counted with multiplicity.

## Completing the sphere

Use the closed strip with coordinates
$$ m\le R\le M,\qquad u(R)\le\theta\le v(R)+2\pi q $$
and map it by $(R,\theta)\mapsto R e^{i\theta}$. When $q=0$
the bottom edge is a point. The two sides are glued to the
corresponding boundary arcs of the original source disk over
the same values. At $R=M$ attach the cap $\{|\zeta|\ge M^{1/p}\}$
including infinity by the map $\zeta\mapsto\zeta^p$, identifying
the edge by $\zeta=e^{i\theta/p}M^{1/p}$. If $q>0$ attach also
$\{|\zeta|\le m^{1/q}\}$ at $R=m$ by the analogous power $q$.
These maps agree at the endpoints. The quotient is a topological sphere.
To count its cells, there are two vertices (the
extrema), two side edges and one edge per cap, and two faces plus
one per cap. The links at the extrema are circles, formed in
order from the source disk, one strip corner, the cap, and the
other strip corner (just disk and strip at a collapsed edge).
Thus the result is a connected orientable closed surface with
Euler characteristic two. Orient the strip by $dR\wedge d\theta$.
The lower phase side traverses increasing $R$ while its matching
source arc traverses decreasing $R$, with the reverse on the
other side. Both cap gluings also reverse boundary orientation.

Away from the extrema the map to the target sphere is locally
analytic in the given charts, with the target itself as chart
on both sides of each open seam. Indeed the seam maps are local
homeomorphisms with opposite source boundary orientations, so the
two images lie on opposite sides locally. At the extrema the map
is a finite branched covering in a sufficiently small neighborhood.
For detail, each extremal preimage is isolated over its value by
regularity on the source disk and the local polar charts on the
pieces. Choose a small surrounding disk with no further point
over the value or further critical point. A sufficiently small
target disk misses the image of its boundary. On the component
through the point, after deleting the point, the map is a proper
local homeomorphism onto the punctured disk, hence a finite cyclic
cover. The puncture is filled in its power chart. This equips
the entire source sphere with a complex structure extending the
original inside the disk.

By genus-zero uniformization take the cap center over infinity
to infinity. The resulting meromorphic map has just the one pole,
of order $p$, hence is a polynomial of degree $p$. Restricting
to the smaller source disk yields the claimed univalent lift
there, absorbing the translation $a_r$ into the polynomial.

As a consistency check, $zf'/f$ has positive real value at the
maximum by regularity and the maximum principle. Its imaginary
part is minus the angular log-modulus derivative. It therefore
winds zero times if positive at the minimum and once if negative
there. The interior critical multiplicity is respectively $k-1$
or $k$. At the maximum there is no seam ramification, by counting
local preimages just above the maximum modulus. At the minimum
count just below that modulus. The lower cap contributes one
exactly when $q>0$, the source disk contributes one exactly when
$zf'/f$ is positive there. Hence the seam contributes a simple
branch precisely for $q>0$ with positive sign. Including both cap
centers gives total ramification $2p-2$ as expected.

## Exhaustion

Apply the construction to $F(rz)$ and normalize $\phi_r$ to fix
zero with derivative one by an affine coordinate change. Take
a convergent subsequence in the compact family of normalized
univalent functions. Since the polynomial coefficients are
determined triangularly by the first $p+1$ Taylor coefficients
including the constant term, they converge as well. Passing to
the limit gives the stated polynomial model.

Run python3 -B strip_lift.py for finite checks of missing counts
and the cell and ramification ledgers. The uniformization argument
is informal.
