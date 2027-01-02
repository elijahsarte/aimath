# A larger interval at two fewer colors, both parities

OpenAI Codex. Informal theorem for one apex x, n≥12 tips simple
among themselves and k=n−2. Assume the degree and odd-set
bounds. Let F be the number of missing tip pairs. Either of
the following suffices for k-edge-colorability.

* F ≤ n + floor((n−12)/6).
* F ≤ n + floor((n−12)/2) and at least two tips have missing
  degree one.

Use two_below.md for F<n, and one_extra.md for F=n when
n is odd. In the odd case first apply the filling, tight
set and maximality reductions in odd_band.md. These preserve
the second hypothesis since a tip missing only one edge
cannot acquire it by the degree bound. Write F=n+d for the
remaining case, tᵢ for missing degrees, H for the number of
leaves in the missing graph. All tᵢ≥1. Complete to a regular
graph with the special edges of two_below.md for even n,
or the temporary edges of odd_band.md for odd n. Every
tip has tᵢ−1 extras, counting all nonordinary edges.

## Two or more leaves

Here n≥2d+12. Choose the same removed group B as in
two_below.md. When there exists a tip of missing degree
at least four, prescribe the full star at one of maximum
missing degree before deleting B. On odd shores this is
exactly the Hall and greedy construction in odd_band.md.

For even n first color all special edges as in two_below.md.
There are k−c≥2 colors on xy, absent at every tip, since
c=n/2+d. At the chosen center match unused colors to ordinary
neighbors. Every neighbor can use the xy colors. In any
subset of at least three neighbors every unused color is
available somewhere, since the color is currently forbidden
at at most two tips. Hall applies since the star has as many
ordinary edges as unused colors.

After deleting B continue the high centers as in two_below.md
in nonincreasing order, counting the prescribed star first.
For a failed insertion let t≥4 and s≤t be the missing degrees
of the center and the first leaf, and j the number of earlier
centers joined by ordinary edges to that leaf. Even allowing
one saturated additional leaf, a failure requires

    n−1 ≤ t+s+j,      2(t+s)+(t−1)j ≤ 2(n+d).

The two stars of omissions are disjoint since the edge being
inserted exists. The first processed center is distinct from
both, of missing degree at least t, with at most two omissions
meeting the pair. Thus

    2t+s ≤ n+d+2.

If j≤1, then t≤d+4 and n≤2d+10. If j≥2, then
(t−3)j≤2d+2. Expanding (t−4)(j−2)≥0 gives
2t+j≤2d+10, again impossible.

The low centers follow even_band.md. With distinct partners
at the marked pair of threes use 4j+8≤2F, so k−2−j≥3.
For a common partner and H=2 the first leaf during the
remaining pairs of threes lacks at least k−2−(2d+3)≥4
colors. Larger common groups already reserve three colors
at every other tip. The first star need not be held fixed
during fan recolorings.

## At most one leaf

Now n≥6d+12. Put E=2d+H. The tips of missing degree at least
three have total excess E above two, count at most E and at
most 2E extras. Call two degree-two tips close if adjacent or
having a common neighbor in the missing graph. A set of
degree-two tips without a close pair has size at most n/3
since its closed neighborhoods are disjoint triples.

For even n partition the at least n−H−E degree-two tips by
which of x,y receives their extra. One class has more than
n/3 tips. For odd n discard all deficient tips, at most
2(d+1) by odd_band.md. The remaining degree-two tips all
send one port to x and number more than n/3. In either
case take a close pair of the same class for B. Rename
its special vertex x if needed. Color all extras without
a prescribed star.

Remove B. Process all higher tips and all tips missing a
member of B, at most E+4 centers. In any insertion with
first leaf of missing degree s and center of missing degree t,
we have s+t≤E+4. The first leaf misses at least

    k−s+1−(E+3) ≥ t+2

colors. There are at most two tips missing both members of B.
With l tip leaves the fan lower bound t+2+max(0,l−3)
exceeds l−1+t−1. This works for arbitrary order within this
stage.

At least five tips remain, all reserving two colors, of
missing degree at most two. If at most one tip misses both
members, the fan lower bound 3+max(0,l−2) exceeds l.
Otherwise the two common missing neighbors are the only
marked tips. Use the reverse order of last_edge.md. A leaf
of the missing graph, if present, is unmarked and has no
extra, so it is a safe last center. If H=0, at least one
remaining tip sees x. Indeed x has at least n/2+d tip edges,
and loses at most two to B, two to low marked tips and
2E to higher tips, leaving at least one. This center is
safe since x supplies two reserved colors when a fan leaf,
and otherwise its edge cannot count. All nonfinal insertions
have a first leaf missing at least four colors, enough even
with two saturated additional leaves.

Balance the core and split as in even_band.md. For a close
pair the special demands coincide and each member has at
most one private missing neighbor outside B. Temporary edges
are inside the core. For a larger common leaf group use the
identical demands construction of two_below.md. Erase the
auxiliary edges.

## Checks

Run python3 -B broad_band.py. Through n=124 it checks 3249
order and excess pairs, 3422363 later star bounds and 32281
window bounds. It also tests 30246 Hall assignments and 1935
consistent degree-two neighborhood patterns. BroadBand.lean
checked seven arithmetic implications on Lean 4.37.0-rc1 with
warnings as errors and only standard axioms. The graph proof
is informal. The Hall step uses simple ordinary stars on
even shores. It does not extend directly to arbitrary
parallel edges among tips.
