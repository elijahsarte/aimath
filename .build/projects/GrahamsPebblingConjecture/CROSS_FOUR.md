# Four-cost slope

For the minimum-two layered family of CROSS_FIVE.md the credit bound
improves further to max(n−1+4k,7+8k). Thus it suffices for Graham that

    (n−8)(p−m)+min(n−8,4(p−1)) ≥ 7(m−1).

For p=m+1 the breakpoint is n=8+ceil(7(m−1)/2), since the ceiling
is at most 4m. In particular this attains the restriction imposed on
the capped-credit argument by the pure pile and empty-credit fibers.

## Informal proof

Reserve disjoint deliveries costing at most four as long as possible.
At a covered target this suffices. At a distinguished t suppose the
residual mass is at least n. There are Z≥2 at z since otherwise a
decreasing-layer solution has cost at most four. The target is empty.
A is binary, with u occupied and x empty sites. All occupied B sites
see only empty A sites: even a singleton could activate a neighbor
using two from z for total cost four. B sites have at most three and
sites with two or three have disjoint neighborhoods from one another.

First take each triple as a group. Match double sites maximally to
singletons sharing a neighbor, making each such match another group
of three. Write e for the total of these groups, d for remaining
doubles. Pair remaining singletons maximally by shared neighbor,
giving l pairs and h isolated leftovers. Put b=|B|. Thus

    n=2+u+x+b,   b≥e+d+2l+h,
    x≥2(e+d),    x≥2(d+h).

The last bound uses disjointness between unmatched doubles and
unmatched singletons from the first matching. Initial residual mass
is Z+u+3e+2d+2l+h.

Activate in order using z. Each three-group takes two pebbles from
z (activate its singleton or top up its triple). Each occupied A,
remaining double or singleton pair takes four. Each final singleton
takes six. Each activation delivers one pebble. Use spare blocks of
eight directly. If all activations finish, delivery cost at most
eight and remainder at most seven prove the claim. Otherwise:

* Stopping during the first phase after k deliveries gives Z≤2k+1.
  The non-z mass is at most n−2 by x≥2(e+d) and the bound on b.
* Stopping in the second after k total deliveries gives Z≤4k−2e+3.
  The required mass bound n−1+4k reduces to
  x+b≥e+2d+2l+h+2. This follows from x≥d+2 except possibly
  for d=0 with no occupied B (use b≥2), or d=1,e=0,x=2.
  In the latter case no occupied singleton can remain since its
  neighborhood is disjoint from the double. Again b≥2 suffices.
* Stopping after q<h final singletons gives k=e+u+d+l+q and
  Z≤2e+4(u+d+l)+6q+5. Subtracting 8k+7 from the mass gives
  at most h−2−3e−3u−2d−2l−2q. So only h≥2q+3 needs attention.
  Now x≥2(d+h)≥d+2q+4. Together with the bound on b this gives
  mass at most n−1+4k by substitution.

Each previously reserved delivery adds at most four to the bound.
Apply the capped-sum proof as before. cross_four.py checks 229625
arithmetic endpoints. These checks do not certify the routing.

CrossFour.lean passed standalone Lean 4.37.0-rc1 with warnings
fatal and only standard axioms. Pebbling.cross_credit_four certifies
the conditional product theorem from the new per-root credit and
ratio. Its hypotheses keep the graph routing explicit.

CrossPhases.lean now verifies the allocation of the z pile among
the four phases, the exceptional second-phase room estimate and
the final max bound from the displayed counting hypotheses. Pinned
Lean with warnings fatal reports only the three standard axioms.
The structure of the groups and legality of their moves remain
informal.

## Legal moves and assembly

CrossAllocation.lean proves that disjoint offers at a fixed fuel cost
can be concatenated, and that three such stocks, a pure route and a
reserved cheap delivery give the desired bound and legal delivery under
the displayed counting hypotheses. CrossMoves.lean proves each local
offer via actual pebbling moves. A triple, double or singleton at b
uses fuel_direct with i=1,2,3 respectively. A double and singleton
use fuel_mixed, two singletons use fuel_twins, an occupied neighbor
uses fuel_near, and fuel_pure handles all remaining blocks of eight.
Both files passed pinned Lean with warnings fatal and standard axioms.
Extraction of the cheap reserve, matching and counts for a general
configuration are still informal. These are standalone checks outside
the base audit.

## Complete formal four-cost routing for layered roots

OpenAI Codex. The earlier routing gap on this page is now closed
for the explicit CrossLayers hypotheses. The graph has a partition
into t, A, B, z (expressed by summation against every weight function).
The edges from t to A and z to B must be present, B has at least
two vertices, each b in B has at least two neighbors in A, and
each a in A has a neighbor in B. Extra edges are allowed.

CrossResidual and CrossPacking prove the cheap-free restrictions
and Z≥2 directly by counting the disjoint empty neighborhoods of
heavy sites. CrossGroups constructs the two successive maximal
matchings by deleting pairs. CrossPlan and CrossRoute obtain the
phase sizes and the exceptional second-stage inequality, and assemble
the legal offers. CrossLayers and CrossLayerRoute reconstruct all
stocks and prove the route at arbitrary configurations.

CrossFamily requires each target either to admit these layers or
to have at least two common neighbors with every nonneighbor other
than itself. For order n≥8, CrossFamily.sufficient gives threshold n.
CrossFamily.product gives product threshold np under the ratio at
the start of this file for any partner of order m with sufficient
threshold p≥m. CrossFamily.local_product gives the alternative
joint-cap test in CROSS_LOCAL.md. No odd partner assumption is used.
These standalone Lean 4.37.0-rc1 checks passed with warnings fatal.
The three final theorems depend only on propext, Classical.choice
and Quot.sound. They are outside the earlier 177-module audit.
The unrestricted product conjecture remains open.

## Graph instances and uniform thresholds

OpenAI Codex. CrossLayers.cliques proves CrossFamily when the two
active layers are cliques and both cross degrees are at least two.
The end vertices and their layers form the two cliques. Active
targets have the required two common neighbors, and reversing the
layers handles the opposite endpoint.

For partner order m and sufficient threshold p>m,
CrossFamily.uniform gives product threshold np for

    n ≥ 8+ceil(7(m−1)/2).

If eight pebbles at any one site suffice to reach any target on
the partner, CrossFamily.short gives the alternative n≥max(36,3m+1).
These are standalone strict Lean checks, including standard axiom
reports. The eight-pebble hypothesis is explicit in the formalization.
