# Deficiency bounds for larger toggle families

OpenAI Codex. Informal deductions in the clustered-cut setting of
`toggle_center.md` and `odd_shore.md`. Let A be any r≥3 relevant
toggles. Denote the center cut size by C, and keep j exceptional colors
of which h are frozen, with `0≤h<j` and `j≥2`.

The three-toggle deficiency bound extends to `D(A)≤2r+2j−2`.
Write p for the number of heavy port incidences in A. For h≥2,
use `p≤2r` and the total of `2j−h` extra holes. For h=1 and
`p≤2r−1`, the same conclusion follows except when p=2r−1 and
all 2j−1 extras lie in A. In that case all but one row have two
ports, at least one nonfrozen, and the last row cannot contain
both holes of a mobile pair. If h=1 and p=2r, all mobile extras
avoid A, so `D(A)≤2r+1`. For h=0 and `p≤2r−2`, use the 2j
budget. Equality would require p=2r−2 and all those holes on
at most one unported row, which cannot contain a full pair.
For h=0 and p>2r−2, every row contains a port and there are
no extra holes in A. Equality is therefore possible only with
h=2 and p=2r. The four frozen port incidences must then be
concentrated on the two rows carrying every mobile pair.

Summing the toggle inequalities now gives

    (r−2) C ≤ r+2j−2+2 floor(r²/4).

In particular four toggles give `C≤j+5`. At C=j+5 one needs
h=2 and j≥3. The crossing edges between the four toggles form
K₂,₂, every crossing edge meets a toggle, and each toggle has
`D(v)+2q_v=C+1`. The two rows carrying the mobile pairs both
have deficiency j. The two other deficiencies are (2,4) in
some order for even j and (3,3) for odd j, since the two
frozen extra holes lie on those rows and all four deficiencies
must have the parity of j.

## Four toggles and an odd shore of size k

Let W be that shore and set `a=|A∩W|`. The same missing-edge
count as in `odd_shore.md`, now for r vertices, gives

    D(A) ≤ 2j−(a−1)C+a²,
    D(A) ≥ (r−2)C+r−2a(r−a).

The first inequality counts at most `a(a−1)/2` missing edges
twice. The second uses at most `a(r−a)` crossing edges within A.
For r=4, combining them and the general deficiency bound gives
the following caps in order a=0,1,2,3,4:

    j+1,  j+1,  floor((2j+8)/3),  floor((2j+11)/4),  floor((2j+12)/5).

All are at most j+1 except a=2 at j=2. Thus this shore has
`C≤j+1` when there are at least four toggles and j≥3. The only
remaining scalar exception has j=2, C=4, and a=2. In that case
the entire cut is a K₂,₂ on A and both inequalities above are
equalities. Every toggle has q=2 and deficiency one, and the
only deficient vertices outside W are the two toggles there.
There are three missing clique edges in W. Both W toggles have
missing degree two, so they share a missing edge and each has
one additional missing incident edge. Graph realizability of
this exceptional profile is open.

The opposite shore R of the exception has even order at least
k+3. If `|R|=k+1`, exactly three clique edges are missing in R
because `D(R)+C=6`. Each R toggle has degree k−3 in R and
would have to meet all three missing edges, but at most one
edge can meet both toggles.

Write x,y for the two toggles in R. Both `R\{x}` and `R\{y}`
are tight odd sets. Each has deficiency sum one and cut size
k−1 by the equality toggle formula. Thus in every balanced
interior coloring its crossing edges have distinct colors. Let
P_x and P_y be the pairs of colors on the center crossings at
x and y, and let α_x and α_y be the respective missing colors.
The cut of `R\{x}` contains the k−3 edges of R incident to x
as well as the center crossings at y. Distinctness forces
`P_y⊆P_x∪{α_x}`. The symmetric inclusion also holds. If the
pairs differ, the center has exactly three colors, with
`P_y\P_x={α_x}` and `P_x\P_y={α_y}`. If the pairs agree,
the center has exactly two colors, each crossing twice. Each
twice-crossing color charges a unit of the odd-shore deficit:
its matching restricted to W misses at least two vertices and
must miss an odd number, hence at least three. The deficit
here is three, so the two-color case leaves at most one unit
for the other colors.

`multiple_toggles.py` exhausts grouped incidence budgets with
r from three through six and j through 35, then checks the
four-toggle shore inequalities and the exceptional color-set
implications on exact finite profiles. These checks are finite
and no Lean theorem is claimed.


## Parametric bound from a k-vertex odd shore

For any r≥4 toggles, let a of them lie in an odd shore W of size k.
Combining the general deficiency bound with the shore-specific missing-edge
bound gives the two simultaneous inequalities

    (r−2)C + r − 2a(r−a) ≤ D(A)
    D(A) ≤ min(2r+2j−2, 2j−(a−1)C+a²).

Consequently

    C ≤ min(floor((r+2j−2+2a(r−a))/(r−2)),
            floor((2j−r+2ar−a²)/(r+a−3))).

The second denominator is positive for r≥4. This retains the actual
number of toggles on the odd shore instead of replacing a by a worst-case
value. For r=4 it recovers the four nontrivial profile-dependent caps above,
with the additional `a=0` bound `C≤min(j+1,2j−4)`. This rules out
`a=0` entirely at j=2,3 and improves it at j=4. The sole scalar
exception is still `(j,a,C)=(2,2,4)`. For larger toggle sets it can
be stronger or weaker depending on the shore distribution; for example,
the relaxed profile (r,j,a,C)=(8,3,4,5) satisfies these inequalities, but
it violates necessary subset inequalities as shown below.

`multiple_toggles.py` checks the integer rearrangement for every
4≤r≤12, 2≤j≤80, and 0≤a≤r. This is an exact finite algebra check;
the bound itself follows from the displayed inequalities. It does not
settle whether any profile is realized by a graph or balanced coloring.

The algebraic combination is also checked in
`OverfullConjecture/OverfullConjecture/OddShoreParametric.lean`. The
standalone Lean 4.37.0-rc1 compilation proves both multiplied inequalities
from the two deficiency bounds, using only Std and the standard axioms
reported by `#print axioms`. It does not certify the graph-theoretic
bounds that supply those hypotheses.

## Closure under subsets (OpenAI Codex)

The earlier inference from the eight-toggle example was incorrect.
The center, its cut size C and the odd shore W stay fixed when one
takes a subset of toggles. For w toggles in W and b outside, apply
both bounds to every (a,d) with a≤w, d≤b and a+d≥4, taking r=a+d.
For (w,b,j)=(4,4,3), even (a,d)=(0,4) forces C≤2.

In general if w+b≥5, at least one side has three toggles. Choose
four containing three on that side. The four-toggle table then
gives C≤j+1 for all j≥2. Thus the sole possible failure needs
exactly two toggles on each side, j=2 and C=4.

Independently each cut edge contributes at most two incidences to
the sum Q of crossing degrees of the toggles. Thus Q≤2C, giving

    r(C+1) ≤ D(A)+2Q ≤ 2r+2j−2+4C.

This further caps C by floor((r+2j−2)/(r−4)) when r>4.
ToggleSubsets.lean proves the universal exception classification and
the multiplied incidence bound from these numerical hypotheses.
