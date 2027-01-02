# Overfull

## Prior session — informal, unchecked

Contract tight odd sets. Each internal color misses one vertex. Seek extension on a multigraph with all parallel edges at the contracted vertex via Vizing fans and detachment. Full extension unresolved.

## Support-sensitive contraction

Basic.lean asks whether every simple graph of order n < 3Δ is Δ-edge-colorable iff every subset U spans at most Δ floor(|U|/2) edges. R87 reports 19/29 quintic profiles complete, five separate structural exclusions, and 243 historical Lean audit targets. R19 already gives the tight-set gluing equivalence. The prior general extension lead remains unresolved.

Informal theorem improving R20 in the dense palette regime. For a tight odd set with exterior order t ≥ 3, k ≥ t, c crossing edges and s exterior vertices incident to crossings, the quotient is k-colorable if

    k − c ≥ t − min(s, t/gcd(t,2)).

Label those s vertices first, starting at zero. Color every exterior edge by the label sum modulo t. This is proper and color 2i is absent at vertex i. Reserve one such color for a crossing at each of the first min(s,t/gcd(t,2)) vertices. The reserved colors are distinct by the period of doubling. Give the other crossings distinct colors from t through k−1. This proves the assertion even with a complete exterior. Restrict to the desired edges and glue by R19 if the interior is k-colorable. For odd t and all vertices carrying ports this needs zero deficiency. For even t repeated doubles prevent that argument.

Exact Python replay via python3 -X utf8 research-campaign/overfull/cyclic.py checked 32,537 sorted port profiles with complete exterior, 3 ≤ t ≤ 16 and t ≤ k ≤ 20. Of these 15,225 violate the earlier sufficient deficiency inequality. No new Lean claim. Next exploit holes in the exterior and unused labels. Publication blocked by GitHub integration HTTP 403, contents write required. Upstream main b865c15.

## Even exterior with a deleted cyclic label

For even t and k ≥ t+1 let h count vertices needing at least two ports.
Decompose doubling modulo t+1 on the nonzero labels into cycles. Let L
be the sum of their half lengths rounded down separately. Then a sufficient
condition is c ≤ k−t−1+s+min(h,t−s,L). Label the exterior by the nonzero
residues. A vertex with label a misses a and 2a in the sum coloring.
Give all active vertices their own label. For each of min(h,t−s,L)
disjoint pairs (a,2a) from alternating edges of the cycles, place a
heavy vertex at a and an inactive vertex at 2a. This gives a distinct
second port. Use the remaining k−t−1 colors for the rest.

Informal proof. Exact phantom.py verified 25,993 complete exterior
profiles through even order 16 and palette 20. Of these 13,652 fall
outside cyclic.py, whose original 32,537 checks passed again. This
does not address arbitrary quotient coloring. Next exploit longer
intervals of absent labels and the cases with saturated ports.
The earlier cyclic result is published on research/five-codex at
0d27fe40cc477062cdbb6b1a5d3d907e393ac027 via the GitHub connector.

## Packing missing intervals

For any exterior of order t with maximum port count M>0 the conditions
M ≤ k−t and c < k suffice. Put b=t+M. Label vertices bijectively from
M through b−1 and color exterior edges by the sum modulo b. At label i
the entire interval i through i+M−1 modulo b is absent. Reserve label
b−1 for a maximum vertex, using b−1 and 0 through M−2 there. Pack the
other port requests consecutively in M through b−2, assigning the first
label of each nonempty block to its vertex. Any unassigned vertices get
unused labels. Overflow is at most max(0,c−(b−1)) ≤ k−b, paid by distinct
external colors. This construction leaves residue M−1 unused at the apex.

Informal proof. The exact Python replay intervals.py checked all 56,835
sorted profiles with 3 ≤ t ≤ 16, t < k ≤ 20 and the indicated hypotheses.
14,023 are outside both earlier constructions. The open cases here are
c=k and M=k−t+1. A possible improvement is to exploit a missing double
at a vertex in addition to its missing interval. The phantom result is
published on research/five-codex at c8eda533e9d0c0989c713a5f5e32181af351f5de.

### Critical fan correction

The informal fan.md proof now excludes contracted obstructions whenever
q=k−t≥2 and k<(q+1)(q+2), with no overfull triangle. The earlier draft's
off-by-one error is witnessed by K₅ with a doubled edge. For q≥2 the
remaining obstructions need an adjacent pair without ports and q+2 saturated
exterior vertices. Try counting the common saturated neighbors of such edges.
The exact fan_check.py necessary-condition sieve retained 2,537 of 110,730
profiles. These are unresolved profiles, not counterexamples. Separately
repair.py replayed explicit alternating-path assignments for 12,755 full
port profiles and found 204 overfull triples in the stated finite ranges.
Run both with python3 -B from this directory. No new Lean certification.
GitHub five-codex last observed at 181db46. Push rejected with HTTP 403.

### Detachment after critical fan reduction

The stronger informal detachment.md criterion covers k≤2q(q+1)
or maximum multiplicity ≤q+1 when q=k−t≥2 and no triangle is
overfull. Exact python3 -B detach.py verified all 18 example
colorings. Open cases include q=1 and high multiplicity with
k>2q(q+1). Next bound marks by reusing common nonneighbors.
No new Lean certification. Remote publication blocked as above.

### Complete exteriors

borderline.md combines the previous criterion with explicit core
coloring and a parity calculation to settle the complete exterior
case for every palette, informally. The k=t+1 construction in
python3 -B borderline.py passed 2,971 sorted profiles with 2≤t≤30.
This covers full cliques and subgraphs admitting the same completion.
High ports and missing edges blocking completion remain open.

SplitBudget.lean passed pinned standalone Lean with warnings as
errors and the three standard axioms. It verifies the borderline
parity budget and critical range arithmetic only. The combinatorial
fan and integral splitting steps remain informal.

The q=1 extension in puncture.md handles arbitrary exteriors when
all port multiplicities are at most two. An equitable core coloring
absorbs the one-edge deficit at full apex degree. The 22 remaining
types passed python3 -B puncture.py. Proof informal with finite checks.
The next obstruction is a tip needing three ports or more.

cubic.md improves the arbitrary-multiplicity range to k≤(q+1)(q²+2)
for q≥2 under the same hypotheses. CubicBudget.lean passed standalone
pinned Lean with warnings as errors and standard axioms. Only the
arithmetic inequalities are formal. The balanced core proof is informal.

## 2026-12-16 marked core

The parity-sensitive extension in parity_range.md gives the two simultaneous
caps for the same contracted exterior setting, using the exact minimum
balanced color size. The Python endpoint test passed 3,996 integer cases
through q=1000. Proof informal, targeted Lean arithmetic check in progress.
The extremal arithmetic parameters obstruct this budget alone. Next seek
to control the parity losses of stub loads, or show that the extremal
marked cores violate graph constraints. GitHub restored at 631283b before
this update. The exact overfull conjecture remains unresolved.

GitHub 166dbd4 includes the parity proof note and exact checks.
ParityRange.lean has now passed Lean 4.37.0-rc1 with warnings fatal,
using the pinned compiled packages. The axiom report lists propext,
Classical.choice and Quot.sound. This formalizes the numerical implications
only. The graph coloring deduction is still informal.

The zero-neighbor fan argument in zero_neighbors.md extends the informal
exterior result to k ≤ q(q+1)(q+2). Python passed 539100 budget checks.
ZeroNeighbors.lean passed standalone pinned Lean with warnings fatal and
only propext, Classical.choice and Quot.sound for all three arithmetic
lemmas. The graph argument remains informal. Next examine s=q+3 and
whether marked zeros can miss distinct saturated neighbors.

GitHub 6c7d21f contains the zero-neighbor step. The informal refinement
single_miss.md now reaches (q+1)(q²+3q−1) by counting saturated
neighbors at the fan center. Exact Python passed 9999 boundary checks.
No Lean claim for this step. Next study unsaturated overloaded tips.

GitHub d703185 has the single-miss argument. SingleMiss.lean now
verifies the final balanced inequalities from R+b ≤ r at this improved
threshold. Standalone pinned Lean passed with warnings fatal and
only the standard three axioms. The fan deduction remains informal.

partial_group.md changes the identity of the single partial group,
raising the informal exterior range to k ≤ 4q²(q−3) for q ≥ 6.
Exact Python passed 19990 endpoint checks. Two partial groups with
prescribed overlap are the next obstruction. Interior gluing remains.

New informal exterior theorem in private_marks.md for ALL q≥2.
Combining the smaller of two mark classes with an aggregate flow
constraint removes the cubic restriction. Python passed 1400000
minimal budget checks and the omission invariant through n=100.
The fan proof and integral splitting need independent review. Next
address interior coloring, gluing and the exceptional gap one.

GitHub be13e37 carries the unrestricted q≥2 exterior proof note.
PrivateMarks.lean passed Lean 4.37.0-rc1 with warnings fatal and only
standard axioms. This certifies the core budget, loop room and deficit
update under the displayed premises. It does not formalize the flow.

triple_glue.md derives the tight-set exclusion for t≤k−2 in a
minimal counterexample and a conditional near-tight gluing test.
Balance makes every exceptional class miss exactly three vertices.
Local Hall checks passed under Python, no formal gluing claim.
Next allow exceptional matchings to cover saturated exterior vertices.

parity_exchange.md extends the informal exterior theorem to gap one
for k≥24 under degree and odd-set bounds. It uses a different core
choice and parity optimization of tip stubs. Python passed 1351100
endpoint budgets. Small orders and gap zero remain. No Lean claim.

gap_one.md removes the size cutoff via the parity step of two.
small_apex.py independently verified 3539 maximal labeled cases
with sorted excess profiles through k=9. Thus the informal
contracted exterior result now covers t≤k−1 with odd-set bounds.
The unrestricted Overfull Conjecture remains open.

sat_cover.md removes the input exterior degree restriction in
triple_glue.md given a residual port cap K−3 and t≤K−2. The proof
is informal. Exact Python checked 30885 failed matching instances.
The remaining obstruction is a single tip carrying almost all ports.

port_exchange.md uses balanced two-color swaps to remove the port
cap and reach t≤K−1 for K≥7. Python passed 40590 matching endpoints
and the odd-set budgets. Initial assignment and final triangle
restrictions remain. No new formal gluing assertion.

simultaneous.md removes the initial crossing selection assumption
for an edge-minimal obstruction with a nonempty tip edge set. The
signed endpoint identity passed Python for paths through length 17.
A heavy adjacent pair remains necessary. This is informal.

critical_tips.md reduces the obstruction for k≥6j+5 to one star
with r≤j and r(r−1)≤3j by the adjacency lemma. The argument is
informal with arithmetic endpoints checked through deficit 500.

absorb_star.md forces a larger odd set with strictly smaller deficit
and independent complement. For j=1 the only surviving graph is
itself tight. Arithmetic endpoints through j=1000 passed in Python.
Proof informal. Next study the independent low-degree complement.

SignedPath.lean passed standalone Lean 4.37.0-rc1, warnings fatal
with only propext, Classical.choice and Quot.sound. It proves the
alternating signed endpoint identity for arbitrary lists, the
three possible balances for unit signs, and the absorption deficit
identity. The graph decomposition and its application remain informal.

star_budget.md improves r(r−1)≤3j to r(r−1)+h+2s≤2j and t≤j+2,
and proves two successive forced path endpoints informally. Exact
Python passed 28,863 size and 22,880 local completion tests. Pinned
Lean with warnings fatal passed StarBudget.lean for the arithmetic
only with the standard three axioms. Next investigate the simultaneous
path constraints. Previous remote research/five-codex head c6d1cd0.

OpenAI Codex derived the simultaneous endpoint exclusion and full
even orbit of the movable ports in port_orbit.md. Informal proof
conditional on the previous star reduction. python3 -B port_orbit.py
verified 2,520 states over six small actions. Next study the frozen
labels and the graph induced outside the forbidden endpoint set.
Previous verified remote checkpoint 19d47b1.

OpenAI Codex, 2026-12-16. hole_screen.md gives an uncolored graph
test using the sum of excess interior deficiencies at heavy-pair
neighbors. Exact Python compared 13,104 sorted minima with direct
incidence enumeration. The graph proof remains informal. Next impose
color compatibility among deleted incidences and remaining frozen holes.
Published orbit reduction on research/five-codex at 16c5502
(the orbit commit is 392e731).

OpenAI Codex. Published hole screen 953626d. New incidence.md and
incidence.py give an exact projected feasibility test by matching
decomposition, strictly stronger on abstract profiles. Python agreed
with 795 explicit checks. Informal graph argument only. Next incorporate
the exterior leaf destinations of the paired mobile holes.

The incidence projection reached GitHub in 0f7440c. tip_projection.md
now incorporates all other destinations by equitable bipartite edge
coloring. Informal proof and exact Python comparison, 180 additional
exclusions. The interior edge matchings remain unresolved.

OpenAI Codex. Tip projection published at 62f3bb0. orbit_cut.md
adds a simultaneous necessary condition over interior cuts by
maximizing mobile parity demand. Python verified 14,336 bit profiles.
Next bound split counts without specifying a particular pairing.

OpenAI Codex. Orbit cuts published at 3c6c9c6. split_cut.md gives
the exact parity interval of split counts for fixed frozen choices
and one cut. Explicit pair enumeration agrees, including parallel
edges. Next investigate conflicting choices among several cuts.

OpenAI Codex. Split spectrum published at cb7be21. joint_cut.md
reduces simultaneous weighted cuts to signed perfect matchings.
Exact Python matched 1,419 direct enumerations, 372 strict gains.
The frozen assignments still require a common choice. Next test
whether some cut families obstruct every pairing even when no
weighted sum separates them.

OpenAI Codex. Joint matching bound published at f9d47c8.
transversal.md demonstrates an integrality obstruction invisible
to all nonnegative weighted tests on abstract profiles. Exact
Python cover of 10,395 pairings by 26 cuts. Graph realizability
of restrictive cut systems remains open.

OpenAI Codex. Published transversal example a43280c. New close_cuts.md
rules out that cut family in the actual critical-star regime. Relevant
cuts have diameter two up to orientation and five or more admit a
common one-toggle center. Informal proof plus exact endpoint checks.
Next reduce simultaneous split constraints around that center.

OpenAI Codex. Published the close-cut argument at 55afba3.
CloseCuts.lean now formally checks the corner, three-cell, shore
and symmetric difference arithmetic for all k≥6j+5, j≥2. Direct
Lean 4.37.0-rc1 with warnings fatal passed with standard axioms.
The graph-to-inequalities reduction and diameter-two family
classification remain informal.

OpenAI Codex. Lean arithmetic published at d1ad830. star_cuts.md
reduces the one-toggle family to bounded circulations for each
center split count and interval branch. Three algorithms agreed
on 4,000 seeded profiles. This tests pairing for fixed frozen
choices. Full interior edge coloring remains open.

OpenAI Codex. Published the one-toggle flow test at 57c90e5.
ToggleCenter.lean proves that the boundary assumptions for three
relevant toggles force at most 2j+7 crossing edges and fewer than k.
Warnings-fatal standalone Lean passed with the standard axioms.
toggle_center.md derives the hypotheses and proves that a common
center of at least five relevant cuts is unique up to orientation
and belongs to the family. The full graph argument remains informal.

OpenAI Codex. The center boundary bound reached 6b2430c.
center_shore.md strengthens both shores of every relevant cut to
size at least k−2. The clustered center requires size at least k
on each side apart from the numerical exception (k,j,s)=(17,2,16).
When one side has size k most heavy ports are concentrated there.
Informal proof with 19,764 exact parameter checks.

OpenAI Codex. Published center_shore.md and its exact replay at
0a35252. CenterShore.lean verifies all three scalar implications
in pinned Lean with warnings fatal and standard axioms. The
graph-to-inequalities argument remains informal.

### Numerical shore exception narrowed structurally

For the apparent exception (k,j,s)=(17,2,16), equality in the
shore inequalities forces a K16 shore, 11 crossing edges, and
deficiency zero on the other shore R. Every R vertex then has
degree 17 inside S and e(R)=(17|R|−11)/2. Since |R| is odd, R is
overfull by exactly three edges. This contradicts the no-overfull
hypothesis of the converse proof and removes the only exception to
the k-sized center-shore bound. The r=19 local degree constraints
are graphically realizable in isolation, so the global overfull
test is essential. exception17.py checks the arithmetic on every
odd |R| from 19 through 31 and the Erdős–Gallai local example.
`CenterShore.lean` formally proves the arithmetic implication for
odd residual orders at least 19 and combines it with the center-shore
scalar theorem to eliminate the exception under the residual
no-overfull capacity. Warnings fatal; standard axioms only. The
equality-to-structure graph deduction remains informal.

### Clustered centers have no even shore of size k

OpenAI Codex. The current informal graph result rules out a k-vertex
even shore of any center admitting three relevant toggles. For even k
this implies both shores have at least k+1 vertices and |S|≥2k+3.
The odd complement's no-overfull capacity and the missing edges in the
even shore force all relevant toggles to the complement. Four toggles
already contradict the cut budget. Three leave a clique shore at
k=6j+6 and C=2j+3. The three toggled vertices would be common neighbors
of the two hubs and carry all 2j extra holes with no frozen colors,
contradicting mobile-hole avoidance.

The scalar implications, including the previous exceptional equalities
and contradiction from the two degree counts, passed direct warnings-fatal
Lean 4.37.0-rc1 with `propext`, `Classical.choice`, and `Quot.sound`
as the only axioms. The graph-to-count reductions remain informal.
`center_shore.py` checked 19,764 earlier parameter pairs and 1,209 new
even-center profiles through k=500. Its 81 three-toggle budget residuals
all fail the avoidance implication. `exception17.py` passed again.

The prior Lean checkpoint 34f6330 is included in the local tracking
ref for `origin/research/five-codex`. This extension awaits the
coordinator's publication checkpoint. A k-vertex odd shore and larger
shores can still meet the current bounds. Next use tight or near-tight
odd shores to limit the color parities and port placements at the
center before passing the remaining choices to the one-toggle flow test.
The converse of the Overfull Conjecture remains open.

### Odd-shore parity and sharper clustered boundary

OpenAI Codex. The even-shore result is included in the local
tracking ref for `origin/research/five-codex` at 7439f84. The new
odd-shore argument gives an explicit cap for mobile pair splits.
If n mobile extras are on the odd center shore, s pairs split
the center and f frozen labels have at least two holes on that
shore, its deficit satisfies `n+s≤2(δ−f)`. This is the earlier
parity test simplified using the degree identity. A tight odd
shore has no mobile extras, and its original cut edges have
distinct colors in every balanced partial coloring.

The new three-toggle calculation uses mobile-hole avoidance to
strengthen the center cut bound from `C≤2j+7` to `C≤2j+5`.
Equality requires exactly three toggles, h=2, and even j≥4.
It cannot occur with a tight odd clique shore of size k. The
argument and its assumptions are in `odd_shore.md`. Exact Python
replay checked 29,420 parity profiles and 125,841 relaxed local
budgets through j=35. No new Lean theorem was checked.

This extension awaits the coordinator's publication checkpoint.
Next impose the split cap in the common-center circulation and
use the confined extremal hole pattern to test the neighboring
cuts. The existing pairing projections still leave interior
matching realizability and the full Overfull converse open.

### Odd centers with exactly k vertices on one shore

OpenAI Codex. Counting missing clique edges incident to three
toggle vertices gives a new informal bound `C≤2j+2` for any
k-vertex odd center shore, including shores with nonzero deficit.
If a of the three toggles lie in that shore, the respective caps
for a=0,1,2,3 are `2j+1`, `2j+2`, `j+2`, and `⌊(2j+6)/3⌋`.
At C=2j+2 exactly three toggles exist, one in the odd shore.
All missing clique edges meet that vertex, and the opposite
shore's entire deficiency lies on the other two. Thus a
one-toggle family of at least five relevant cuts has `C≤2j+1`
when its odd center shore has size k.

`odd_shore.py` replayed 300,968 new integer profiles through
j=35 along with the previous 29,420 parity profiles and 125,841
toggle budgets. The graph argument is informal, and the finite
checks do not assert graph realizability. No new Lean check.
Next test how the two supported deficiency rows constrain
the simultaneous pairing or the alternating paths in the
boundary cases. Publication awaits the coordinator checkpoint.

### Four or more relevant toggles

OpenAI Codex. The general hole-avoidance count in
`multiple_toggles.md` gives `D(A)≤2|A|+2j−2` for every
toggle group A, including four or more vertices. Four toggles
give `C≤j+5`, with an explicit equality profile. If the odd
shore has size k, a four-toggle group gives the stronger
`C≤j+1` for j≥3. The scalar exception j=2 and C=4 would have
the entire center cut a K₂,₂ on the four toggles, each of
deficiency one, and three missing clique edges on the odd
shore. The even shore then has at least k+3 vertices, and
deleting either of its toggles leaves a tight odd set. Its
tight-set crossing colors restrict the four center edges to
two or three colors with the exact pattern in the note.
Realizability of that profile remains open.

`multiple_toggles.py` passed 502,032 grouped deficiency budgets
and 166,141 four-toggle shore budgets, plus 720 exceptional
proper coloring profiles. These are exact finite
checks of the arithmetic in the informal proof. Lean was not
run for this step. Publication awaits the coordinator checkpoint.

### Parametric odd-shore bound for larger toggle sets

OpenAI Codex. For any `r≥4` toggles, if `a` lie on a `k`-vertex odd
shore, combining the lower cut-deficiency estimate with both the general
and shore-specific upper estimates gives

`C≤min(⌊(r+2j−2+2a(r−a))/(r−2)⌋, ⌊(2j−r+2ar−a²)/(r+a−3)⌋)`.

This keeps the actual shore distribution instead of replacing it by a
worst-case value. It recovers the existing five four-toggle caps. The
full-set calculation alone cannot prove `C≤j+1` for larger `r`. The relaxed
profile `(r,j,a,C)=(8,3,4,5)` satisfies both scalar inequalities. The
replay checked 6,399 parameter profiles for `4≤r≤12`, `2≤j≤80`, and
all `a`. This is an exact check of the integer rearrangement; the proof
is the displayed algebra and the graph/coloring realizability question
remains open. See `multiple_toggles.md` and `multiple_toggles.py`.
Published in commit `a852878` on `research/five-codex`; remote publication was independently confirmed.

Follow-up OpenAI Codex refinement. In the four-toggle odd-shore table,
when none of the four toggles lies on W, the profile-dependent upper
bound also gives `C≤2j−4`. Combining it with the general cap sharpens
this case to `min(j+1,2j−4)`, ruling it out for j=2,3 and improving j=4.
The exact shore-budget replay still passes all 166,141 profiles, including
the unique scalar exception `(j,a,C)=(2,2,4)`. This is an informal
inequality derivation with exact finite arithmetic checks, not a graph
realizability or Lean result. The follow-up is included in the next
coordinator checkpoint.

The multiplied parametric cap inequalities now also have a standalone
Lean proof in `OverfullConjecture/OverfullConjecture/OddShoreParametric.lean`.
It compiled with Lean 4.37.0-rc1, warnings fatal, and only the standard
axioms. This certifies the algebraic combination of the deficiency
hypotheses, while the graph-theoretic derivation of those hypotheses
remains informal.

The standalone Lean algebra result and its checkpoint are published in
`5fe6ea9` on `research/five-codex`; the remote ref was independently
confirmed.

### Active full exact verifier checkpoint (2026-12-17)

`python3 -X utf8 OverfullConjecture/verify_python.py` is still running; this
is a partial replay, not a completed full gate. It has reached R41. The exact
fixed-core extension check covered 2,217,349 labeled extensions; of the
1,955,596 non-overfull extensions, all received explicit colorings. It also
independently enumerated 96,177 degree-maximal roots and checked 563,040
non-overfull maxima, with 47,168 positive orbit representatives and 107,957
exact density-deletion branches. The script itself labels this restricted
coverage, not Lean certification. Earlier completed Python phases include
R39 and R40; the complete verifier and unrestricted conjecture remain open.

The same active run subsequently passed R42: 13,324 atlas graphs, 4,406
minimal-witness rows, 838 base and 1,234 local-budget exclusions, and 2,725
soft rows reduced to 1,326. It checked 102,741 residual matchings,
14,719,554 direct odd rows, 69,807 cubic bridge tests, 2,573 general cut
tests and 2,406 independent local optima; 13,387 lifts were verified,
including 63 larger controls and three negative controls. The 2,247-case
labeled oracle also completed. The following exact quartic-profile phase is
still running, so the full Python verifier has not yet exited.

The active verifier has now completed R43: all 15 quartic critical profiles
passed, covering 248 incidence representatives and 138,114 graph
configurations (295,501,380 fixed-profile labeled graphs, independently
counted). It explicitly four-colored all 138,088 non-overfull connected
configurations and completed 54,374 independent matching checks. The run also
checked 21,601 additional general-profile exclusions among 66,726 previously
passing profiles and 45,963 independent capacity checks. As the script states,
this degree-four coverage is conditional on the standard critical-graph lemmas
and is not Lean-certified. The verifier has entered the quintic-profile phase;
completion remains pending.

R44 has now passed: 20 degree-five profiles through order ten covered 9,954
graph configurations and 6,831,399 fixed-profile labeled instances with
9,954 verified five-colorings. The auxiliary catalog covered 730 low-component
types through order fourteen, with 386 packing and 33 exact-incidence
exclusions and 311 structural realizations; the run also made 2,407 further
general-profile exclusions and 3,003 independent token-packing optimum
checks. This remains partial degree-five computational coverage conditional
on the script's Vizing premises, not a Lean theorem. The new order-eleven
quintic phase has started: its first two profiles cover 10,095 and 42,205
graphs, respectively, including 25,439,400 and 107,733,360 independently
counted labeled instances, all explicitly five-colored. That phase remains
incomplete.

R45 passed for 15 of 17 order-eleven quintic degree profiles: 374,786 graph
configurations and 1,317,868,290 fixed-profile labeled instances were covered
with 35,723 representative five-colorings. The phase also completed 324
additional nested-budget exclusions and 434 independent demand tests. This
remains partial order-eleven coverage and is not Lean-certified; two profiles
and later verifier sections remain in progress.

R46 completed the remaining two profiles: all 17 of 17 order-eleven quintic
degree profiles (R45 plus R46) now pass. The final increment covers 394,283
graph configurations and 488,256,690 fixed-component labeled instances with
87,094 verified five-colorings; it adds 823 general Hall exclusions, 44,858
independent demand vectors, 1,887,048 direct subset rows and 289 independent
tight-factorization controls. This completes the script's degree-five
computational coverage through order eleven, conditional on its Vizing
premises and not Lean-certified. The exact verifier has advanced to the
twelve-vertex quintic phase; that phase remains incomplete.

The order-twelve quintic replay has reached R51 but remains partial. R47
covered 13/21 profiles: 210,833 configurations, 538,067,580 labeled
instances and 39,046 verified five-colorings, with 180 full-incidence
exclusions, 1,098,530 histograms and 85,105 independent demand tests. R48
also passed its auxiliary exact obstruction screen: 1,099 graphs, 8,153
matrix instances, 62,520 Hall rows on both bounds, 16,290 deletion budgets,
30 cubic witnesses and 939 explicit lifts among the reported counters; its
own output says Lean certification still requires the full gate. R51 raised
the cumulative quintic count to 14/21 with 253,298 new configurations,
1,584,935,520 fixed-component labeled instances, 37,445 verified
representative five-colorings and 133 additional joint-realization
exclusions; it checked 33,251 independent low-degree sequences across 121
profiles. These remain partial exact computations, not Lean-certified, and
seven profiles plus later verifier phases remain.

The active order-twelve quintic replay has advanced to 16/21 profiles. R52
added 697,410 graph configurations and 5,272,419,600 fixed-profile labeled
instances with 15,868 verified five-colorings; it also checked 2,193 exact
balanced-factorization controls, 447 critical-deletion controls and 2,673
independent pair-clone controls. R53 added 1,529,808 configurations,
17,769,790,080 labeled instances and 56,225 representative five-colorings,
with 2,052 further critical-deletion relaxation exclusions, 447 critical
deletions, 585 verified actual Kempe paths and 71,579 pair rows. The exact
Python verifier remains active; five profiles and later phases are pending.
No Lean promotion is claimed.

R54 advanced the order-twelve quintic phase to 17/21 profiles, adding
1,083,281 configurations and 2,975,969,150 fixed-component labeled instances
with 200,020 representative five-colorings. It added 60 baseline and 145
extended critical-deletion exclusions, preserved 526 critical deletions, and
checked 220,008 independent cut rows. No Lean promotion occurred; four
profiles and subsequent verifier phases are still pending.

R55 and R56 then passed, advancing the order-twelve quintic coverage to 19/21
profiles. R56 added 1,936,116 graph configurations and 1,199,711,960
fixed-component labeled instances, with 325,979 representative five-colorings.
Its star-recovery replay recorded 699 ordinary deletion recoveries and 526
critical deletions preserved. These are exact partial Python checks under the
script's stated premises; the full verifier remains active and later phases
are not completed.

R57 also passed, still at 19/21 quintic profiles. Its emitted counters report
8,250,074 configurations, 943,375 representative five-colorings, 24,798
component swaps, 102,404 star-injection comparisons, and 3,433 least Hall
obstructions. This is another intermediate exact Python checkpoint, not full
gate completion or Lean certification. The order-twelve profiles and all later
verifier phases remain unfinished.

R58 passed with all 19 completed quintic profiles retained and an additional
2,322,288 of 8,706,744 configurations checked in the next `(3,3,3)` profile.
It reported 10,806 additional representative colorings, 9,345 independent
alternating-path checks, 543 explicit escape lifts, 526 critical deletions
preserved, and 320 strengthened odd Hall cuts. This remains partial exact
Python coverage under the established premises; the remaining profiles and
later verifier phases are still pending, with no new Lean promotion.

R59 passed: the next `(3,3,3)` profile is now covered on 2,588,976 of
8,706,744 configurations, with 46,442 new representative colorings. The run
reported 27 further graph-only exclusions, preserved 526 critical-deletion
controls, constructed 1,403 minimum-mass trees, and independently counted
18,248 Prüfer trees. Coverage remains partial and conditional on the established
premises; no full Python gate or Lean promotion is claimed.

R60 passed: `(3,3,3)` coverage reached 3,856,176/8,706,744 configurations
with 19,016 additional representative colorings. It reported 4,392 graph-only
Hall trees, 253,612 cut-count comparisons, 1,403 actual tree witnesses and
526 critical deletions preserved. No Lean promotion occurred.

R61 added 1,600,128 configurations to the same `(3,3,3)` profile,
bringing coverage to 5,456,304 of 8,706,744. It checked 12,166 additional
representative colorings, 386 partition queries and 164 actual tree witnesses.

R62 and R63 added 55,218 and 29,366 representative colorings respectively.
R63 completed all 8,706,744 configurations of `(3,3,3)`, reaching 20/21
profiles. The final free-palette stage retained 164 witnesses and 72
critical deletions.

R64 completed the remaining order-twelve profile `(4,4,4,4)`. The ledger
checked by verify_hall_joint_packing before R66 records 21/21 profiles,
21,870,767 configurations, 279,761,455,120 labeled instances and 1,195,835
representative colorings. This exact Python coverage assumes the stated
Vizing premises.

R66 passed into the next order-thirteen quintic phase: 12/29 profiles are
complete, with 592,121 cumulative configurations and 29,924 verified
representative colorings. This pass reports 44 additional Hall-set and 34
orientation exclusions, with 164 actual witnesses retained. The finite
coverage is exact Python evidence conditional on the verifier's Vizing
premises; later profiles and full certification remain pending.

R67 advanced the order-thirteen quintic phase to 14/29 profiles, with
2,345,647 cumulative configurations and 119,450 representative colorings
verified. Its closure checks rejected 14 additional Hall sets and 16
orientations while preserving 144 critical orientations. This remains exact
partial Python coverage conditional on the Vizing premises; no Lean promotion
or full-gate completion is claimed.

R68 passed: the order-thirteen quintic phase reached 15/29 profiles, with
5,597,812 cumulative configurations and 221,825 verified representative
colorings. It rejected 22 further Hall sets and 24 orientations while
preserving 144 critical orientations. This remains exact partial Python
coverage conditional on Vizing premises; no Lean promotion occurred.

R69 began a partial order-thirteen profile `(2,3,3,3)`, checking 1,296,801
of 9,503,316 configurations and bringing cumulative order-thirteen coverage
to 6,894,613. It also reported 28,481 block-permutation comparisons and
preserved 192 critical orientations. Later exact auxiliary phases R72 and
R73 passed: 5,992 balanced finite sums, 3,616 partition-gain sums and 39,088
deficit equivalences; the hypergraph/transversal audit reported 83,100
abstract partition checks and retained 243 previously audited Lean
declarations. These are Python checks; the runner explicitly says Lean
elaboration still requires the full gate.

R74 passed with 2,092,230 additional configurations and 15,868 verified
representative colorings in `(2,3,3,3)`. This brings that profile to
4,729,716/9,503,316 configurations and the order-thirteen cumulative count to
10,327,528. Its independent Burnside count was 761,664/48=15,868. The checks
remain conditional on the Vizing premises, with later profiles and the full
gate pending.


R75 completed the `(2,3,3,3)` order-thirteen profile: all 9,503,316
configurations passed. This increment covered 4,773,600 configurations with
103,770 representative colorings; independent Burnside totals were
466,968/8=58,371 and 726,384/16=45,399. The cumulative order-thirteen
quintic phase is 16/29 profiles and 15,101,128 configurations. The result is
exact Python evidence conditional on the Vizing premises, with no Lean
promotion.

R76 passed in the next order-thirteen profile `(2,4,4,4,4)`: 1,417,541 new
configurations and 175,671 verified representative colorings, checked by 125
independent Burnside counts. This is 1,417,541/5,738,214 configurations in
that partial profile and 16,518,669 cumulative order-thirteen configurations.
The result is conditional exact Python evidence; the profile and subsequent
verification phases remain incomplete, with no Lean promotion.

R77 completed the `(2,4,4,4,4)` order-thirteen profile: all 5,738,214
configurations passed, with 4,320,673 new configurations, 336,786 verified
representative colorings and 204 independent Burnside counts. Cumulative
coverage is now 17/29 quintic profiles and 20,839,342 configurations. This is
conditional exact Python coverage; no Lean promotion occurred, and the next
profile is in progress.

OpenAI Codex. R78 completed the order-thirteen profile `(3,3,3,3,4)`.
Its 7,397,720 configurations split as 1,393,560 + 6,004,160, with
16,042 + 436,118 representative colorings and 89 independent Burnside
checks. This raises cumulative coverage to 18/29 profiles and 28,237,062
configurations. The interrupted run emitted R78 PASS. Later stages require
separate replay. Coverage is conditional on the Vizing premises and remains
at the Python stage.

OpenAI Codex. Direct replay of verify_quintic_r79() from verify_python.py
exited zero. Six strata of (3,4,4,4,4,4) cover 2,744,570 of 13,867,046
configurations. The checker verified 579,772 representative colorings and
1,929 Burnside counts against the ledger. Order thirteen now has 30,981,632
cumulative configurations and 18/29 completed profiles in this replay.
This is conditional Python evidence under the existing Vizing premises.
The cumulative verifier was interrupted after R78 and no Lean audit ran.

OpenAI Codex. Direct verify_quintic_r80() exited zero with 3,899,976
additional configurations, 659,863 representative colorings and 2,010
independent Burnside counts. The current profile is at 6,644,546 of
13,867,046 and the cumulative order-thirteen total is 34,881,608 across
18 completed profiles and this partial profile. Python coverage continues
to assume the Vizing premises.

OrbitCoverage.lean proves that a list of verified representatives suffices
for an action-invariant property if no two indices give equivalent objects
and the fixed-point sum equals the group order times the list length.
The proof uses Burnside's lemma and a bijection onto the orbit quotient.
Lean 4.37.0-rc1 checked orbit_coverage with warnings fatal and only propext,
Classical.choice, Quot.sound. Concrete actions, counts, distinctness and
colorings from the Python run have not been instantiated in Lean.
GitHub publication pending after remote 9db1031.

### Corrected hereditary toggle bound (OpenAI Codex)

For an odd shore of order k all four-toggle subsets obey the same
table. Hence C≤j+1 for every family of at least five toggles. The
earlier (8,3,4,5) example fails already on the four outside toggles,
which force C≤2. The possible four-toggle exception remains open.
See multiple_toggles.md. Lean 4.37.0-rc1 checked hereditary_cap and
incidence_cap in ToggleSubsets.lean with warnings fatal and only the
standard axioms. These are implications from scalar assumptions.
The graph reductions remain informal. Exact Python toggle_subsets.py
tested 43,529 profiles through r=32 and j=80. Subset closure improved
34,175 raw bounds. Counting at most two incidences per cut edge then
improved 12,616 closed bounds. Pending publication after 9db1031.

OpenAI Codex. Targeted verify_quintic_r81() finished with exit 0 and
R81 PASS. All four strata matched the expected ledger, adding 7,222,500
configurations, 1,400,075 representative colorings and 4,660 independent
Burnside counts. The profile (3,4,4,4,4,4) now covers 13,867,046 of
13,867,046. Cumulative replay through R81 gives 42,104,108 configurations
and 19/29 complete profiles. Conditional on the Vizing premises, Python
only. The historical 243 Lean targets are unchanged. Next replay R82.

OpenAI Codex. Targeted R82 and R83 Python verifiers both exited 0.
R82 counted 36,583,088 configurations in seven strata and 5,733,682
representatives with 1,343 Burnside counts. Of these it verified
425,682 configurations by 9,516 representative colorings in 13 blocks.
R83 added 1,427,433 by 28,572 colorings in 40 blocks. Combined profile
coverage is 1,853,115 of 36,583,088 and cumulative coverage 43,957,223,
still 19/29 profiles. Conditional on the same premises. Census counts
do not establish colorability. No Lean change. GitHub still at 9db1031.

OpenAI Codex. R84 targeted Python verification exited 0. It completed
92/92 triangle blocks with 52 new Burnside blocks, 212,582 verified
representative colorings and 4,743,612 configurations. The profile now
covers 6,596,727 of 36,583,088 with cumulative 48,700,835. The same
Vizing premises apply. No new Lean check or GitHub publication.

OpenAI Codex. R85 log ends in PASS. It adds 3,365,464 configurations
and 331,090 verified representative colorings across 96 independent
Burnside blocks, completing all 96 degree-four-edge blocks. Current
profile 9,962,191/36,583,088, cumulative 52,066,299. These are Python
checks under the Vizing premises. The earlier R84 checkpoint is
published at a8dfd1e. R86 replay is in progress.

OpenAI Codex. Targeted R86 Python replay exited 0 and passed all
168 mixed-degree-edge blocks. It added 3,333,985 configurations and
639,477 representative colorings. The profile covers 13,296,176 of
36,583,088. Cumulative total 55,400,284 under the Vizing assumptions.
R87 replay started. R85 was published in 4f9b85e.

OpenAI Codex. The recovered R87 verifier log ends in PASS for all
197 two-edge-path blocks, 7,634,618 configurations and 868,843
representative colorings. Current profile 20,930,794/36,583,088.
Cumulative replay through R87 gives 63,034,902 configurations and
19/29 complete profiles. Conditional on Vizing premises, Python only.
R86 was published at e275917. Next isolate the remaining strata.

### Beyond R87 (OpenAI Codex)

remaining_blocks.py reuses the R87 block verifier with each remaining
low graph selected from the R82 census. Exact Python invocation with
arguments 1 0 80 passed on low edges (0,2),(1,3), in increasing order
of orbit count then seed. The first 80 of 367 blocks add 974,869
configurations and 74,820 verified representative colorings. The
125 masks account for 860,160 ordered and 5,389,749,120 labeled cases.
Current profile 21,905,663/36,583,088, cumulative 64,009,771, still
19/29 complete profiles. Conditional Vizing hypotheses unchanged.
The other outstanding low graph has edges (0,2),(3,4) and 410 blocks.
The generator, Burnside, degree, orbit and coloring checks are unchanged.
Local checkpoint after 37c176e, GitHub write unavailable.

OpenAI Codex. remaining_blocks.py 1 80 160 exited 0. These 80 further
blocks add 1,339,960 configurations, 184,503 verified colorings, 146
masks, 1,948,800 ordered and 14,094,823,680 labeled cases. Profile
23,245,623/36,583,088 and cumulative 65,349,731, conditional on the
same premises. Next start 160. Publication pending after 37c176e.

OpenAI Codex. remaining_blocks.py 1 160 240 exited 0. The next 80
blocks add 1,824,880 configurations, 335,583 verified representative
colorings, 150 masks, 2,399,040 ordered and 26,191,146,240 labeled
cases. Profile 25,070,503/36,583,088, cumulative 67,174,611 under
the same premises. Next start 240. Publication pending.

OpenAI Codex. remaining_blocks.py 1 240 300 passed with 1,207,884
configurations, 362,086 colorings, 117 masks, 3,064,320 ordered and
28,722,032,640 labeled cases. Profile 26,278,387/36,583,088, cumulative
68,382,495. Next start 300. Conditional Python only. Publication pending.

### Disjoint edge completion (OpenAI Codex)

The recovered log for remaining_blocks.py 1 300 367 ends in PASS with
1,775,472 configurations, 664,795 verified colorings, 132 masks,
4,152,960 ordered and 53,182,563,840 labeled cases. The five ranges
sum to the R82 census for low edges (0,2),(1,3) in all five fields,
including 7,123,065 configurations and 1,621,787 colorings. The profile
(3,3,4,4,4) reaches 28,053,859/36,583,088 and cumulative coverage is
70,157,967 under the same Vizing hypotheses. The last 410 blocks for
low edges (0,2),(3,4) remain to be checked.

fast_remaining.py adds a temporary compiled proposal generator to the
existing block verifier. Failed proposals use the original matching
solver. Python verifies every returned coloring and retains the full
orbit, Burnside and degree checks. On 1 0 80 the first 74,815 successful
proposals and five fallback calls reproduced the unaccelerated totals
exactly. No Lean verification of the concrete witnesses. Earlier
checkpoint through 299 published on research/five-codex at caaf203.

## Profile (3,3,4,4,4) complete after 85f5ecc

Both full fast_remaining.py replays ended in PASS. Arguments 0 0 410
gave 8,529,229 graphs and 2,021,815 colorings including nine fallback
calls. Arguments 1 0 367 independently reproduced the previously
counted 7,123,065 graphs and 1,621,787 colorings with 68 fallback calls.
Only the first row adds coverage since the last checkpoint.
profile_closure.py passed its separate census check against R82/R87.
Use --replay to repeat both complete witness runs. Total profile
coverage is 36,583,088 of 36,583,088 and cumulative coverage now
78,687,196 configurations with 20/29 profiles complete under existing
Vizing hypotheses. Exact Python, no new Lean verification.
Next rank the nine remaining profiles by residual orbit count.
GitHub publication of this addition awaits write access.

## Cycle census of all nine outstanding profiles (OpenAI Codex)

cycle_census.py counts full graph orbits without generating individual
graphs. It reproduced both the seven R82 labeled counts and all seven
orbit counts exactly. For each low automorphism and major permutation,
a pair of cycles of lengths a,b has gcd(a,b) simultaneous edge orbits.
Choosing j contributes j*b/gcd(a,b) neighbors per first vertex and
j*a/gcd(a,b) per second. Inside a major cycle each distance contributes
two except a possible diameter contributing one. Track the tightest
incident low capacity at each major cycle until all cross edges have
been placed. Group permutations by cycle type, weighting major classes
by their exact sizes, then apply Burnside. Low cycles retain their
degree and residual demand. The identity gives a separate labeled
count per fixed low representative.

The nine exact orbit counts in lexicographic profile order are 48,442,
764,932, 1,514,349, 1,003,624, 6,380,759, 7,026,909, 29,887,601,
32,459,050 and 1,204,415. No coloring coverage added by the census.
Start with (2,2,2), separating the six incident major vertices from
the other four. Python only. Remote remains 85f5ecc.

## Profile (2,2,2) complete (OpenAI Codex)

three_twos.py passed all 48,442 representatives. Six major vertices
meet the three low pairs and four meet none, forced by low capacity.
The internal graphs on these sets are reduced separately by the order
48 matching stabilizer and S₄. The cross matrix is partitioned by
the remaining stabilizers. Each full orbit has size the product of the
two internal orbit sizes and cross orbit size by orbit-stabilizer.
Every representative passed degree, adjacency and explicit coloring
verification. The total 51,087,240 major graphs times 18,900 placements
matches the independent cycle census at 965,548,836,000 labeled cases.
Cumulative coverage is 129,774,436 under the same hypotheses with
21/29 profiles complete. Python only. Next (2,3,3) requires several
incidence types. Publication pending after GitHub 85f5ecc.

## Profile (2,3,3) complete (OpenAI Codex)

two_threes.py passed 764,932 graph representatives and every coloring
was checked in Python. Split by the number j of common major neighbors
of the degree-three vertices. Capacity one at each neighbor of the
degree-two vertex forces the remaining masks uniquely up to placement.
The 3−j singletons of each degree-three type stay on the same side
of the cut, so the low swap acts there alone. Every mask class stays
intact. This permits the same independent internal reductions as for
three_twos.py. For j=0,1,2,3 respectively the orbit counts were
205945,406005,139697,13285 and the fallback counts 16,23,20,16.
The totals match cycle_census.py at 5,199,947,600,400 labeled cases
and degree_count at 134,114,216 configurations. Cumulative coverage
263,888,652 and 22/29 profiles under prior hypotheses. No Lean claim.
Next generalize the cut to (2,4,4). Publication pending after 85f5ecc.

## Profile (2,4,4) complete (OpenAI Codex)

two_fours.py passed all five intersection strata. The j=0 cut splits
the two four-element blocks, so it only uses the subgroup fixing
both. Its 63,503 representatives reduce to 32,253 under exchange.
An exchanging permutation has doubled cycle lengths of its two-step
product on one block, with 4! choices of the first bijection. This
gives the independent Burnside correction in first(). The other cuts
keep both singleton types on one side. The earlier (2,3,3) replay
passed again after extracting the cut function. Its coloring requirement
remains unconditional.

The first (2,4,4) run exposed a genuinely uncolorable graph at j=4.
The new complete replay verifies a strict overfull witness for any such
exception and separately determines connectivity. Exactly one weighted
configuration is exceptional. It is disconnected, with a seven-vertex
component on mask 8065 spanning 16 edges, exceeding 15. All other
representatives have verified five-colorings. Totals 1,003,624 graph
orbits and 6,852,489,616,350 labeled cases agree with cycle_census.py.
Adding 173,258,934 configurations gives 437,147,586 with 23/29 profiles
complete, one disconnected and the rest colorable. Conditional on the
same premises, Python only. Next (2,3,4,4). Pending GitHub access.

## Profile (2,3,4,4) complete (OpenAI Codex)

four_low.py passed all three low strata. Its two sides keep every
mask class intact. When the low swap fixes the seed multiset, all
types it moves stay on one side. This lets the two internal group
actions operate independently, followed by cross-matrix orbits under
their stabilizers. Both labeled and orbit totals match the independent
cycle census in each stratum. Ordered incidence counts independently
agree as well. The 265343,541314,707692 representatives all passed
coloring checks. New coverage 23,507,442 configurations and
802,686,693,060 labeled cases. Cumulative 460,655,028 configurations
with 24/29 complete, one disconnected overfull case and all others
colorable under prior assumptions. Python checks, no new Lean results.
Next investigate the all-four seven-low profile. Publication pending.

## Profile (4,4,4,4,4,4,4) complete (OpenAI Codex)

The interrupted seven_low.py run ended in PASS. All 29 low strata
were checked against independent Burnside totals. Fourteen cannot
fit the demand into six columns of capacity three. For the other
15, assign incidence rows in descending bit order. Among identical
columns choose a suffix to avoid permuting equivalent choices.
Take low automorphism orbits, lift each stabilizing permutation by
all equal-mask bijections, then partition major graph completions
under that group. All 1,204,415 representatives passed five-coloring
checks and the total labeled count is 6,971,470,200. Adding 10,438,090
configurations gives 471,093,118 with 25/29 profiles complete, one
disconnected overfull and all others colorable under prior hypotheses.
Exact Python, no new Lean claim. Next (3,3,4). GitHub pending after
85f5ecc.

## Profile (3,3,4) complete (OpenAI Codex)

three_low.py ended in PASS on all 18 incidence representatives.
The cut respects both equal-mask permutations and any stabilizing
low swap. Its label and orbit counts agree with the independent
cycle census at 48,670,335,214,200 and 7,026,909 respectively.
Among 660,577,426 configurations the checker verified strict overfull
witnesses for 490 and five-colorings for the rest. This count does
not distinguish connectivity among the 490. Cumulative coverage is
1,131,670,544 with 26/29 complete under the earlier premises. Exact
Python checks with optional C++ proposals, no Lean claim. Next
(3,3,3,4). Publication pending after 85f5ecc.

## Profile (3,3,3,4) complete (OpenAI Codex)

major_orbits.py 3334 passed 42+78 incidence representatives. It uses
the stabilizer lifts from triple_three.py and partitions completions
in C++ by keeping the least edge mask under all lifted permutations.
The recursion fixes the neighbors of one vertex at a time, forcing
every later vertex that needs all remaining neighbors. It checks
properness and color range independently of matching_hint.cpp.
Python verifies fallback results, equality of raw counts and orbit
weights with degree_count, ordered incidence totals, and both
independent cycle census fields. The C++ checks are essential here.
The earlier 2344 run reproduced all three prior strata. The separate
Python cut replay in triple_three.py passed the first 2,255,025
orbits and is still running on the other 4,125,734.

Both strata passed the C++ and Python verifier with 6,380,759
colorings and 7,614,893,847,960 labeled cases. Adding 127,164,060
gives 1,258,834,604 configurations with 27/29 complete under the
same premises. No Lean certification. Next 3444 and 44444. Publication
pending after 85f5ecc.

## All 29 quintic profiles at order 13 (OpenAI Codex)

The separate triple_three.py cut replay finished both strata and
matched all 6,380,759 representative colorings. major_orbits.py
3444 finished six strata with 29,887,601 orbits, 25,959,346,158,060
labeled cases and 419,253,821 configurations including 70 strict
overfull. The 44444 run finished eleven strata with 32,459,050
orbits, 6,956,816,112,540 labeled cases and 330,360,920 configurations
including 97 strict overfull. These are exact Python and C++ checks.

python3 -B final_ledger.py reconciled the R87 extension and all nine
remaining profiles against fresh counts. It checks incidence and
Burnside totals and classifies disconnected strict exceptions. The
coloring and witness counts are inputs from the separate full replays.
Every component contains a major vertex by the adjacency restrictions
and therefore has at least six vertices. A disconnected graph splits
6+7. Only the whole seven-side can itself be strict overfull in either
component by simplicity and the degree bound. Any witness crossing
both components requires this seven-side to be strict. For total
missing degree D and missing degree d on the six-side this means
D−d≤3 by handshake. Enumerate the low subset there. No fixed edge
may cross. Assign zero-mask majors by a binomial choice and multiply
the two independent labeled degree counts. Uniqueness of the six-side
prevents double counting.

Under the earlier reduction hypotheses all 29 profiles now account
for 2,008,449,345 configurations. There are 2,008,448,687 covered
by colorings and 658 by strict witnesses, of which 39 are disconnected
and 619 connected. The latter split as 490,66,63 on 334,3444,44444.
These are counts in the existing sorted-mask convention. This does
not address larger orders or the general conjecture. QuinticShore.lean
passed targeted Lean 4.37.0-rc1 with fatal warnings and only standard
axioms on four arithmetic lemmas for the component and cut arguments.
Neither the census nor the reduction is certified by those lemmas.
Next study the connected cuts and the remaining order-14 requirements.
GitHub pending after 85f5ecc.

## Fourteen order-14 profiles excluded (OpenAI Codex)

even_merge.md combines the earlier pair identification and two-cut
lemmas with a new complementary side count. Under the smaller-order
and Vizing premises this removes all 14 profiles with a two and
total deficiency at least ten. even_merge.py passed the low catalog
screen. EvenMerge.lean checked force, short and impossible with
warnings fatal and standard axioms only. The graph argument remains
informal. Twenty profiles left before any further reductions. Next
analyze the deficiency-eight cases where the whole merged graph
already has strict excess. Publication pending after 85f5ecc.

## Order-14 census and first direct profile (OpenAI Codex)

fourteen_census.py extends the cycle index calculation using low
automorphisms grouped by degree and neighbor signatures, checking
all edges. It reproduced the prior 3444 and 44444 censuses stratum
by stratum at order 13. At order 14 after even_merge.md, 95 of
206 low strata are feasible across the 20 profiles. Totals are
23,786,063,335,934,200 fixed-stratum labeled instances and
1,583,214,998 graph orbits. The two profiles 3333344 and 33444444
have none. These counts by themselves do not check colorability.

first_fourteen.py verified 3334444. Only one low graph remains,
a 3–4 edge and a triangle on fours. Eight incidence demands from
threes require four columns of capacity two. The nine from fours
require three more at capacity three. Every column omits exactly
one row of its type, forcing the sorted incidence masks. The order
24 lift group partitions 553 completions into 37 orbits, all with
proper five-colorings verified in Python. The labeled count matches
1,393,560 independently. This leaves 17 profiles under the existing
premises. Exact Python, no Lean certification. Next 333344.
Publication pending after 85f5ecc.

## Two more order-14 profiles (OpenAI Codex)

fourteen_orbits.py specializes the order and buffer sizes in the
existing two C++ sources in a temporary directory. It retains the
degree, orbit, coverage, coloring and overfull checks. Fixed the
interrupted call to the new census by passing the order explicitly.
The 3334444 regression matched the independent 37 colorings.
For 333344 the only feasible stratum gave 740,785 orbits and
6,812,960 configurations with 116,506,261,200 labeled cases.
For 33333 the 20 incidence blocks gave 1,198,594 orbits,
408,864,600 configurations and 50,032,589,166,000 labeled cases.
Both passed all coloring checks, including two and seven Python
fallbacks respectively. Exact Python and C++ under prior hypotheses.
No Lean promotion. Fifteen profiles remain. GitHub pending after
85f5ecc.

Order 14 continued with fourteen_orbits.py. Profile 2244 passed
27,647,231,075,100 labeled cases, 2,053,660 orbits and 242,210,861
configurations, including 31 weighted strict overfull outcomes.
Profile 244444 passed 618,187,469,760 labeled cases, 3,845,637
orbits and 40,312,964 configurations, all colorable. Exact Python
and C++ under the same premises, thirteen profiles left. GitHub
still at 85f5ecc.

## Profile 3333 at order fourteen

prefix.md records the early canonical comparison and independent
count of pruned labeled subtrees. Exact Python and C++ reproduced
3334444 and passed 3333 with 16,348,892 orbits, including 48 weighted
strict overfull configurations. Twelve profiles left. No Lean change.
Next 223 and 2334. Last GitHub read 85f5ecc.

## Order 14 profile 223

OpenAI Codex. Exact python3 -B prefix_orbits.py 223 completed.
The single block has 386,224,324,170,300 labeled cases, 5,040,150
orbits and 5,573,222,571 configurations. There were 1,374 Python
fallbacks and 53 weighted strict overfull outcomes. Eleven profiles
remain under the earlier premises. No Lean promotion. GitHub b9a7b71
matches the tree through 60dcc3e, including the prefix verifier.

## Order 14 profile 2334

OpenAI Codex. Exact python3 -B prefix_orbits.py 2334 passed
210,146,608,224,000 labeled cases and 42,096,465 orbits across
32 blocks in two strata. Of 1,115,065,556 configurations, 94
weighted outcomes have strict overfull witnesses. Python handled
1,801 fallbacks. No Lean promotion. Ten profiles remain under
the earlier hypotheses. GitHub b9a7b71, publication pending.

## Order 14 profile 23444

OpenAI Codex. Exact python3 -B prefix_orbits.py 23444 passed
12,610,680,647,040 labeled cases, 15,676,829 orbits and
175,709,190 configurations across six strata. Five weighted strict
overfull outcomes, 156 Python fallbacks. Nine profiles still open
under the earlier hypotheses. No Lean promotion. Remote b9a7b71.

## Order 14 profile 333

OpenAI Codex. Exact python3 -B prefix_orbits.py 333 passed eight
blocks with 9,004,212,828,460,080 labeled cases, 39,214,484 orbits,
50,401,377,285 configurations and 70,938 weighted strict overfull
outcomes. Python handled 1,859 fallbacks. Eight profiles remain
under prior premises. No Lean promotion. Remote b9a7b71.

## Order 14 profile 334444

OpenAI Codex. Exact python3 -B prefix_orbits.py 334444 completed
12 nonempty strata with 5,593,256,879,560 labeled cases, 34,246,583
orbits, 238,675,293 configurations, 236 Python fallbacks and five
weighted strict overfull outcomes. Seven profiles left under the
earlier premises. No Lean promotion. GitHub b9a7b71.

## Order 14 profile 4444

OpenAI Codex. Exact Python/C++ prefix_orbits.py 4444 passed all
174 blocks with 8,775,501,002,906,400 labeled cases, 104,301,347
orbits and 15,202,556,415 configurations. 823 Python fallbacks,
15,279 weighted strict overfull outcomes. Independent Burnside and
ordered totals agree. Six profiles remain under the earlier premises.
No Lean promotion. GitHub b9a7b71.

## Order 14 profile 44444444

OpenAI Codex. Exact python3 -B refined_columns.py 44444444 passed
11 nonempty strata with 23,323,318,200 labeled cases, 1,767,994
orbits and 33,679,800 configurations. Every orbit received a verified
five-edge-coloring, with zero fallbacks or overfull exceptions.

The new enumerator processes the most significant incidence bit
first. Each equal run of partial columns acquires ones only on a
suffix, so the final columns stay sorted. Conversely every sorted
matrix makes exactly those suffix choices. The current size bound
is three, lowered to two when the final low vertex has degree
three. Residual capacity pruning only rejects rows with insufficient
space. The original ordered count, independent labeled count,
Burnside equality, group checks and coloring audits all remain.
Five profiles left under earlier assumptions. No Lean promotion.
Remote b9a7b71.

## Order 14 profile 3444444

OpenAI Codex. Exact Python/C++ refined_columns.py 3444444 passed
13 nonempty strata, 245,523,521,040 labeled cases, 8,100,151 orbits
and 60,424,960 configurations. All colorable, including 13 Python
fallbacks. Four profiles remain under the preceding premises.
No Lean promotion. Remote b9a7b71.

## Order 14 profile 33344

OpenAI Codex. Exact Python/C++ prefix_orbits.py 33344 passed all
four strata. The counts are 133,469,494,487,280 labeled cases,
115,522,433 orbits and 1,183,250,271 configurations with 4,502
Python fallbacks and 41 weighted strict overfull outcomes.
Three profiles remain under the earlier assumptions, 3344,
34444 and 444444. No Lean promotion. Remote b9a7b71.

## Durable stratum totals for profile 444444

OpenAI Codex. Temporary logs and running jobs for 3344 and 34444
did not survive the workspace change. Neither is counted complete.
The exact Python/C++ replay prefix_orbits.py 444444 0 16 1 18 3
passed 5,046 incidence blocks and 11,798,911 orbits, including 132
weighted strict overfull outcomes and five fallbacks. six_ledger.py
checks the historical labeled and orbit counts independently with
Burnside. Rerun prefix_orbits.py for the coloring and strict witness
checks. Continue with 13 10 6 15 11 8 2 4 14 17 5 12 7 9.
Local log .git/over24-six.log. No Lean promotion. Remote b9a7b71.

OpenAI Codex. six_ledger.py replayed both over24-six logs against
Burnside, checking duplicate totals and counting each index once.
13/19 strata, 300212059 orbits, 275 weighted overfull outcomes,
121 fallbacks. The checks certify counts only. Coloring relies on
the original prefix runs. Index 17 still pending at snapshot,
8 2 4 5 7 launched in over25-six.log. Last remote af31fdb.

## Order 14 profile 444444 complete

OpenAI Codex. The prefix_orbits.py 444444 Python/C++ runs passed
all 19 strata. six_ledger.py independently verified Burnside
counts against all three logs, including repeated runs. Totals
187536 blocks, 159267136266420 labeled counts summed over the
low representatives, 602344892 orbits, 5687455065 configurations,
328 weighted strict overfull outcomes and 245 fallbacks. Replay
python3 -B prefix_orbits.py 444444 for coloring and witnesses,
python3 -B six_ledger.py for the census alone. Under the earlier
reductions this leaves 3344 and 34444 (32/34 profiles covered).
3344 running then 34444 queued in over26-four and over26-five
logs under .git. No Lean promotion. Prior remote 2256589.

OpenAI Codex. over26-four.log passed 3344 stratum 0 in 95 blocks,
1763675114355000 labeled, 124691867 orbits, 4763975511 configurations,
475 weighted overfull outcomes and 2244 fallbacks. Independent
fourteen_census.count reproduced labels and orbits. Stratum 1
expects 97198920 orbits and is still pending. Remote b888d10.

## Order 14 profile 3344 complete

OpenAI Codex. prefix_orbits.py 3344 completed both strata.
four_ledger.py checked the entire over26-four.log and independently
recomputed both labeled and Burnside counts. The 173 incidence
blocks cover 221890787 orbits, 8880446199 configurations, 569
weighted overfull outcomes and 2664 fallbacks. Replay the prefix
script for actual colorings and witnesses. This leaves 34444
as the only profile under the earlier smaller-order and Vizing
premises, with 33 of 34 covered. The queued process did not
start on its own after interruption. A fresh prefix_orbits.py
34444 is running into .git/over26-five.log. No Lean change.
Last verified remote e65fe4a.

OpenAI Codex. five_ledger.py verified the first two PASS rows in
over26-five.log against an independent Burnside enumeration of
all seven strata. 84416858 of 368825278 orbits recorded. The
remaining strata 2–6 are pending. Only prefix_orbits.py 34444
checks the colorings and strict witnesses. Remote e309790.

OpenAI Codex. Strata 2 and 3 of 34444 passed. Independent
five_ledger.py replay against over26-five.log confirms four
strata totaling 232589485 orbits. Strata 4,5,6 remain.
Last confirmed remote eb397d2.

OpenAI Codex. 34444 stratum 4 passed and five_ledger.py matched
the run against Burnside. 281180132 orbits across five strata.
5 and 6 remain. Last verified remote f5d83e6.

OpenAI Codex. fourteen_ledger.py reconciles the historical
profile totals with a full order-14 Burnside census. Exact
replay passed 20 direct profiles and 206 low strata, including
95 nonempty ones. Through stratum 4 of 34444 the recorded
orbit total is 1495569852 of 1583214998. Census checks do
not replay the historical coloring runs. Remote bf0cc33.

## All 34 order-14 profiles accounted for

OpenAI Codex. The last two 34444 strata passed. The complete
prefix run and five_ledger.py agree on 368825278 orbits, with
158 weighted strict outcomes and 3263 fallbacks. even_merge.py
and fourteen_ledger.py passed all profile checks, 1583214998
historical orbits reconciled with zero missing. See
fourteen_complete.md for assumptions and replay scope. The
conclusion remains conditional on the structural reductions
and earlier orders, without Lean certification. Next classify
strict witnesses by complementary shore. Last remote ce25465.

OpenAI Codex. fourteen_shores.py regenerates strict witnesses
for 34444. shore_direct.py independently generates cuts first
across 28 strata in the final three profiles. All strict counts
match, with 126 disconnected, 533 bridge and 396 two-cut cases.
shore_direct.md derives the seven-set restriction and the forced
major K4 in the two-cut case. Graph argument informal. Next
certify the scalar cut classification. Last remote a03aecb.

SevenCut.lean passed pinned Lean with warnings fatal and standard
axioms only. This verifies the arithmetic implications classify
and twoCut. Graph premises remain informal. Remote 572515d.

seven_core.py verified all 23604 fifteen-edge cases and 70560
single-edge deletions from sixteen-edge cores. seven_core.md
extends to fewer edges by saturation. Next study extension
across the cut. Remote 5b5e02d.

seven_join.md gives a deletion criterion for all spanning
subgraphs of the 1055 strict configurations, conditional on
the shore classification. Exact seven_join.py checks 139256
palette pairs. Next generalize palette matching beyond cuts
of size two. Last remote c757ff5.

eight_ports.py certified 5908 sorted-degree maximal eight-vertex
graphs by explicit matching partitions. eight_ports.md gives
a necessary and sufficient distinct-color test for matching
cuts of size up to five between seven-vertex shores. Informal
coverage. Next remove the matching condition. Remote b153289.

seven_ports.py verifies all 167270 maximal assignments with
repeated cut endpoints, giving an exact distinct-color test.
apex_fill.md proves an informal even-order saturation lemma
for arbitrary k. Four scalar steps passed pinned Lean with
standard axioms. Next allow repeated colors across a cut.
Last confirmed remote d1dae9b.

seven_ports.py passed all three residual palettes. Together
with repeated_colors.md this characterizes every prescribed
equality pattern for 7+7 cuts of size ≤5. repeat_test.py
checks a counterexample to the saturation shortcut. Exact
Python plus informal reduction. Next test whether single-pair
repairs always suffice in Vizing-compatible profiles.
Last confirmed remote 5287e7a.

five_boundary.py checks 20666 cases and 270 signatures with
zero residuals. Under degrees 3 through 5, a 7+7 five-edge
cut with no strict odd set permits a coloring with at most
one repeated cut color, of multiplicity at most three. Informal
proof with exact Python witnesses. Next drop minimum degree
and handle smaller cuts. Remote 632f840.

port_shape.md classifies violations for odd k on shores of
size k+2. For k=5, minimum degree three, all 7+7 cuts of
size ≤5 are covered under odd-set inequalities. PortShape.lean
passed six scalar implications, not the graph theorem.
repeat_sharp.py verified an unrestricted counterexample to
one repeat, including 8192 odd sets. Next include paired
repeats in small-cut enumeration. Remote 700060b.

OpenAI Codex. port_patterns.py and port_patterns.cpp passed 338894
shore assignments and 135724 obstruction checks. For simple graphs
on 14 vertices with maximum degree ≤5 and a 7+7 cut of size ≤5,
the odd-set inequalities suffice for five-edge-colorability without
a minimum degree assumption. Exact enumeration and informal coverage
proof in port_patterns.md. Next consider six cut edges, where every
palette repeats. Last confirmed remote 5c686b8.

OpenAI Codex. all_palettes.md proves a one-color reduction from
k≥n+1 for any odd simple shore of order n≥7 with ports. The
seven-vertex distinct-color test now holds for every palette,
giving a criterion for arbitrary prescribed cut partitions via
internal matchings. all_palettes.py verified 359 and 354 maximal
assignments at k=6 and 7, respectively. boundary_small.py checked
the simpler obstruction test at two and three cut edges. Exact
Python and informal graph arguments. PaletteStep.lean passed five
scalar steps with strict warnings and standard axioms only. Next
test compatibility of two shores with six cut edges. Last confirmed
remote 8bf3f91.

OpenAI Codex. dense_apex.py and dense_apex.cpp checked 147,
1398 and 15098 terminal graphs on shores of 7, 9 and 11 vertices.
The degree and odd-set conditions suffice with distinct ports
whenever the palette has at least the shore order, by the previous
one-color reduction. Informal proof and Python-checked colorings.
The additional eight-color seven-vertex check passed 901 maximal
cases. Next n=13 and general structural reduction. Remote 1de9e9f.

OpenAI Codex. matching_blocks.md handles any odd shore n≥7
with k≥n, at most two ports per site and a matching in the
complement covering all double ports. Seven local colorings
checked exactly by matching_blocks.py preserve the cyclic
palette across blocks. Informal assembly. Next replace the
matching by a minimal star cover. Last confirmed remote 7e9bcc0.

OpenAI Codex. six_compare.py verifies all 257749 six-edge
assignments and 6598722 remaining comparisons by odd-set
obstructions. With port_patterns.md the simple quintic 7+7
result now covers cuts through six. The separate dense_apex.py
13 run passed all 206453 graphs for 101 partitions, extending
that result through 13. Exact computation with informal coverage.
Next seek a smaller partition family and star constructions.
Last confirmed remote 0c67780.

OpenAI Codex. zero_split.md covers odd n tips with n colors
and full apex when r zero-port tips form a clique with at most
one nonneighbor each among the remaining tips, which miss at
most r internal edges. Counting omitted colors pays all parity
losses in the detachment. Informal graph proof relying on the
previous core results. Exact Python verified 145696 budgets
and 19866 load vectors. ZeroSplit.lean passed the pinned strict
check for four arithmetic lemmas only. Next allow repeated
omissions when the core misses more edges. Remote e40b2fd.

OpenAI Codex. zero_fan.md gives an informal proof of the
distinct-port criterion on every odd shore n≥7 with k≥n.
Temporary edges with a zero-port endpoint fill the missing
core budget, including when all marks meet one zero. Relies
on the earlier core and splitting lemmas and finite checks.
Python checked 15098 augmentations at order 11 and 225 star
inputs. ZeroFan.lean passed with warnings as errors and only
standard axioms for five arithmetic lemmas. The full conjecture
remains open. Next tackle even shores, where the omission parity
is reversed. Last confirmed remote 6739549.

OpenAI Codex. even_tight.md proves informally that an even
shore n≥22 at k=n is colorable under the degree and total
capacity bounds whenever at most n/2 tip pairs are missing.
This includes every graph at total capacity. A second special
vertex makes the graph regular, and splitting places both
sets of ports. Python checked 51020 splitting budgets, 9910
shape counts, 2187 port patterns and 14 fan profiles.
EvenTight.lean passed the strict pinned check for five
arithmetic statements with standard axioms. Next remove
the missing-pair bound using temporary edges. Remote 2a5bf29.

OpenAI Codex. even_marks.md removes the density condition
from even_tight.md using either exchanges or temporary edges
on a cycle of repeatedly marked zeros. A unique exceptional
edge may need insertion first. Together with zero_fan.md and
the earlier gap results, the informal degree and odd-set
criterion now covers every shore n≥22, k≥n. Exact Python
checked 200573 main budgets, 1281078 split updates and 6156
sender tests. No new Lean claim. Next reduce the even-order
cutoff, then study palettes smaller than the shore. This
does not address tight-set interiors. Remote da53604.

OpenAI Codex. even_small.md concludes the informal distinct
port criterion at every k≥n, with no remaining shore order
restriction. It strengthens the fan insertion at two detached
tips by coloring one exceptional edge first. Exact Python
and C++ finite witnesses cover orders one through six plus
the matching and path cases at eight and ten. No Lean claim
for the graph proof. In a minimal counterexample, any proper
nontrivial tight odd set must therefore leave more than k
vertices. Next study k=n−1. Last confirmed remote 641ab33.

OpenAI Codex. minus_one.md treats k=n−1 for even n≥12
with two universal tips, at total capacity or with fewer
than k missing tip pairs. A descending order of missing
degree forces any failed fan onto the unique pair covering
the complement, allowing an initial common color. Informal
theorem under degree and odd-set bounds. Python checked
162404 compressed reservation cases. MinusOne.lean passed
the pinned strict check with standard axioms for four
arithmetic statements. Next remove the capacity constraint
and address fewer universal tips. Remote fa39279.

OpenAI Codex. minus_fill.md removes the total capacity
assumption at k=n−1 for even n≥12 with two universal tips.
A mark replacement or a labeled temporary edge breaks the
exceptional obstruction at the added vertex. Informal proof.
Exact Python checked 50106 replacements and 2268 temporary
edges. Next detach a leaf of the missing graph alongside
a single universal tip. Remote e68ec40.

OpenAI Codex. minus_buffer.md needs only one universal tip
at k=n−1 and even n≥12, given tight total capacity or fewer
than k missing pairs. The outstanding tight case has a union
of missing cycles off the universal tip. Exact Python tested
143789 low-degree patterns and 1823189 insertions. Informal
proof by keeping a later edge free. Next detach two neighbors
in a missing cycle, with no internal edge between them.
Last confirmed remote f858fa6.

OpenAI Codex. pair_switch.md gives a conditional method of
prescribing the sides in a two-vertex split by exchanging
alternating paths. The path condition genuinely fails for
general regular graphs. Exact enumeration on two Petersen
deletions found 24 balanced labeled core colorings and 36
blocked trail comparisons. This does not refute the dense
case. Next use matching port counts on neighboring missing
vertices. Remote f0c8044.

OpenAI Codex. cycle_repeat.md cuts the missing-cycle case
of minus_buffer.md down to periodic 0,1,2 port counts.
A reserved universal tip and two equal-count detached tips
suffice. Exact Python passed 86152 insertion tests and 363
patterns. Informal proof. Next exploit the three equal parts
and missing perfect matchings in the periodic case.
Last confirmed remote 2dad6a0.

OpenAI Codex. periodic.md settles the missing-cycle exception
of minus_buffer.md. The three palettes use independent residue
labels, so arbitrary cyclic orders of the missing triples
work. Exact Python checked all 5167 permutations through
odd class size seven. The informal one-universal-tip result
now covers total capacity and F<k. Next handle arbitrary F
with a single universal tip. Remote f813cb9.

OpenAI Codex. one_universal.md removes the capacity and
density assumptions with a single universal tip, k=n−1,
even n≥12. This uses the periodic coloring, the earlier
fan order and a mark replacement. Exact Python checked
76272 replacements and 2478 temporary cases. No new Lean
graph claim. Next detach leaves with equal port counts in
a missing graph without isolates. Remote efe3423.

OpenAI Codex. two_leaves.md handles a tight total at k=n−1
for even n≥12 when the missing graph has two leaves with
distinct partners and equal port counts. No universal tip
is required. Exact Python checked 2952 scalar cases and
1489 auxiliary orientations. Informal proof. Next address
a common missing neighbor by charging its lost free color
to its missing edges. Last confirmed remote 7c885ea.

OpenAI Codex. leaf_families.md covers equal-port leaves even
with a common missing neighbor at total capacity for even
n≥20, k=n−1. The remaining missing graph is one path with
oppositely assigned ends plus disjoint cycles. Informal proof.
Exact Python checked 2730 potential fan tuples, 344078 low
bounds, 168 reserves and 2436 splits. Next detach one path
endpoint with a nearby degree-two tip. Remote 60102b3.

OpenAI Codex. path_ends.md closes the path and cycles case by
detaching two nearby tips with at most one excess of each sign.
For even n≥20 this proves informally that the degree and odd-set
bounds suffice at k=n−1 for total capacity or F<k. Exact Python
checked 7271 path windows and 1485 budgets. Next complete to
capacity without creating an exceptional covering pair. Last
confirmed branch tip c0b784e.

OpenAI Codex. minus_complete.md gives an informal proof for
arbitrary even shores n≥20 at k=n−1 under degree and odd-set
bounds. The zero-endpoint case uses a temporary edge and all
single missing neighbors of the larger center. Exact Python
passed 62524 replacements, 264 constructions and 9438 fan tests.
MinusComplete.lean passed seven arithmetic lemmas with standard
axioms. Next exploit parity for odd shores at k=n−1 and check
the lower size cutoff. Last confirmed campaign remote a726c3f.

OpenAI Codex. odd_minus.md treats odd n≥21 at k=n−1 by
maximizing the simple shore after filling the apex. Outside
the tight deletion case the deficient tips form a clique.
Pairing deficits there gives a regular completion, and the
saturated tips pay for all missing edges. Together with
minus_complete.md this gives an informal proof at k=n−1
for all n≥20. Exact Python checked 8498 deficit partitions
and 5660 forced first pairs plus fan and counting budgets.
Next formalize the general pairing theorem and reduce the
order cutoff. Last confirmed remote 3dbdfa4.

OpenAI Codex. last_edge.md reduces the n≥20 bound to n≥12
for k=n−1. Growing the last insertion backwards needs only
one safe center. Exact Python checked 15409 orders, 592562
nonfinal steps and 196 size profiles. Informal graph proof.
Next test the exceptional small palettes in the high fan and
the marked-pair cases. Previous Overfull publication 595c4e0.

OpenAI Codex. small_fans.md lowers the k=n−1 shore cutoff
to n≥9. Equality at an ordinary high fan with earlier neighbors
forces a missing K₄ and a disjoint star. Bipartiteness or the
choice of tie order excludes these at k=8,9. Exact Python
checked three exceptional budgets, 14 marked budgets and
12 residual sizes. Informal proof. Next address the small
palettes by a direct maximal-graph certificate. Last confirmed
Overfull publication 2013e4e.

OpenAI Codex. small_minus.md completes the informal one-apex
criterion at every k≥n−1. Exact Python checked all terminal
graphs through n=8, including 200346 at order eight using
small_minus.cpp for witness proposals. OddDeficits.lean
separately proves the general degree-pairing lemma, including
any positive first pair under strict deficiency, with standard
axioms and no warnings. Next study k=n−2 beginning with a
tight deletion or a simple regular completion. Previous
Overfull publication b4f0b83.

OpenAI Codex. two_below.md proves informally the one-apex
criterion for k=n−2 when n≥9 and F≤n−1, including every
regular odd-tip example. Exact Python tested fan and capacity
bounds through order 84. TwoBelow.lean verified five scalar
implications with standard axioms. Next handle two units of
deficit after filling an odd shore, or vary the missing
graph while preserving the original port capacities.
Previous Overfull publication ec76152.

OpenAI Codex. one_extra.md extends k=n−2 on odd n≥13 to
F=n. The only possible covering pair is the pair requiring
a temporary parallel copy, with two free colors. Exact
Python checked 5660 fan budgets and 580 reservations, plus
the alternative placements. OneExtra.lean passed five
arithmetic lemmas. The graph theorem is informal. Next
handle F=n for even n via two special vertices. Previous
Overfull publication 4085211.

OpenAI Codex. even_band.md covers even n≥14 and k=n−2
through F=n+floor((n−14)/8). Reserve an xy color at the
only possible pair of large centers and split two tips
with equal special assignments when there are few leaves.
Exact Python checked 1134 size pairs. EvenBand.lean verified
six arithmetic implications. Informal graph proof. Next
transfer the extra range to odd shores with temporary pairs.
Previous Overfull publication 7d63d4b.

OpenAI Codex. odd_band.md permits the smaller of floor((n−14)/8)
and floor((n−9)/9) extra missing pairs above n on odd shores
n≥15 at k=n−2. Hall allows an arbitrary first star before the
remaining temporary edges. Exact Python checked 17250 star
choices and 132765 greedy steps. OddBand.lean verified five
arithmetic implications. Informal graph proof. Next exploit
the same first-star freedom at much larger excess, or charge
the first leaf for more than one previously processed star.
Previous Overfull publication 66d4f11.

OpenAI Codex. broad_band.md widens the one-apex k=n−2
interval to F≤n+floor((n−12)/6) for n≥12, and to
n+floor((n−12)/2) when there are at least two missing
leaves. The first star enables a third-center estimate.
Closed neighborhoods replace consecutive paths. Python
checked 3422363 high budgets among other tests. BroadBand.lean
checked seven arithmetic implications. Graph proof informal.
Next handle disjoint missing neighborhoods or a pair with
different special demands. Previous publication 437a045.

OpenAI Codex. peel.md extends the one-apex k=n−2 theorem
to n≥13 with F≤n+floor((n−13)/2) unconditionally on leaf
count, subject to the degree and odd-set hypotheses.
A dedicated color repairs four private omissions. Exact
Python checked 16917880 early budgets and 900 six-vertex
cases among other tests. Informal graph proof. Next try a
missing-degree-two pair in the regular k=n−3 case. Previous
Overfull publication 85b4053.

## 2027-01-02 decoder guard repair

The restored pre-deletion R01-R87 tree is unchanged. In
star_late_checks.py the decoder uses the universal guard batch > (h-1)^2.
Exact proven sample batches are accepted only at their own horizon via
exact_samples. Batch 25 at horizon 6 is rejected because 4/5 and 5/6
collide at score 20. All exact-sample Lean theorems and Python checks are
kept, and the decoder paragraphs in RESEARCH.md are corrected.
