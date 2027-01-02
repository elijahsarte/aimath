# Triangle counts with prescribed neighbor types

OpenAI Codex. Assume the determinant threshold and binary Gram of
triangle_ray.md, and the retained neighbor lists with a nonempty
opposite option as in price_shift.md. Every such realization in
profile 9 has at least five triangles, improving the four obtained
from the degree profile. The same method raises the requirement
to six for 178 of 16540 lists in profile 9 and 3798 of 3871 lists
in profile 14. Counts refer to list records, without identifying
different records that may have no realizations.

Let U consist of indicator columns for the vertex types. Given the
sizes nᵢ, degrees dᵢ and directed type adjacency counts Lᵢⱼ, both

    P = Σ Lᵢⱼ dᵢ dⱼ,
    Uᵀ(R−tI)U = (24−t) diag(n) − nnᵀ + 4L

are known. A failed positive pivot in symmetric elimination bounds
the least eigenvalue above by t, since any positive definite R−tI
would remain positive definite on these independent columns.
Search on a thousandth grid and use this t in triangle_ray.py.

The lists also determine the number w of length-two paths with
unordered endpoint types i,j by counting pairs of stubs at each
middle vertex. There are N=nᵢnⱼ possible endpoint pairs for i≠j,
or N=binom(nᵢ,2) for i=j. If w=aN+b with 0≤b<N, then the sum
of binom(common neighbors,2) over these pairs is at least

    N binom(a,2) + ab.

Moving one unit from a larger count to a smaller count separated
by at least two decreases the sum. Add over type pairs and halve,
rounding up, because each simple four-cycle has two opposite pairs,
including cycles with chords. This lower bound on F costs at least
.128 triangles per cycle by the eight exact corners at the chosen
nodes. The wedge upper bound of wedge34.py exceeds or equals the
resulting minimum in every case. Thus this test alone does not
eliminate lists.

Run python3 -B triangle_lists.py. Exact Python arithmetic on the
retained data, with informal graph and interpolation arguments.
The earlier list coverage hypotheses are unchanged. No Lean claim.
