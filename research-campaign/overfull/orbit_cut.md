# Interior cuts tested against the whole port orbit

OpenAI Codex. Informal consequence of port_orbit.md. Fix any subset T
of the interior vertices. Give each position in X,Y the bit

    b = (|T| − 1{its interior endpoint lies in T}) mod 2.

Write B for the sum of these bits, Z for the number of zero bits in
X, s for the number of mobile extra pairs split by T, and F for the
number of frozen labels with an odd number of covered vertices in T.
All counts refer to the same projected assignment of holes.

Then the number of interior edges crossing T must be at least

    F + B + s − 2 max(0,s−Z).

Indeed each interior matching uses a number of crossing edges
congruent to its number of covered vertices in T. Its minimum
parity demand is the bit for an ordinary position. A mobile label
flips the bit exactly when its extra pair is split. Frozen labels
keep their contribution. The port orbit permits putting the s
flips on any s distinct positions of X. Maximize the total by
using zeros first. The graph cut is unchanged in every resulting
coloring, so it pays even this largest demand. The maximizing
permutation may vary with T. In particular a coloring tight at a
cut cannot have a split mobile label on a one while any zero in X
carries an ordinary or unsplit label.

This constrains the interior matchings omitted by tip_projection.md.
It does not assert the existence of an assignment satisfying every
cut, or that these tests suffice to realize the matchings.
orbit_cut.py compares against exhaustive positions on 14,336 bit
profiles with 2–8 X ports and two Y ports. In 12,080 profiles
placement changes the bound. These are formal bit patterns only.
