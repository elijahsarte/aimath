# Pentagon reserve inequalities

Write the cycle as t-a-i-j-b-t. The base has order n, ordinary
threshold p at r and the odd double-delivery condition at p.
For a configuration of size at least 5p+d, consider the following
scalar relaxation. Use x,y for ceiling masses at i,j and a,b for
ceiling masses at the corresponding adjacent layers. Let u,v be
the pair counts at i,j.

* The direct transfer to the three centered layers requires x+y>2p+d
  for failure. Removing one ear at a time requires x+a>p+d and
  y+b>p+d. Gateway charges cap both arm sums at 2p.
* On the first arm require a≤p, u≤x≤u+n. If u+a≥p, withdraw p−a
  pairs from i to its gateway. With x+y>3p−a the remaining prism on
  i,j has ceiling mass above 2p. Two at (r,i) pay one at (r,a),
  and the gateway has at least p other pebbles. Thus impose
  u+a<p or x+y+a≤3p, and likewise on the other arm.

PentagonBarrier.lean proves the exact feasibility threshold for
these scalar inequalities when n≤p. They have a solution precisely
for d < max(⌊2p/3⌋, n−1). These abstract integer witnesses are
neither graph configurations nor counterexamples. The separate
pentagon_budget.py checks the projection at 13,104 inputs and
enumerates 11,968 threshold cases through p=32.
