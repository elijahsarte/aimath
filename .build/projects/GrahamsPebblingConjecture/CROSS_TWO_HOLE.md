# Order-ten cyclic product with one missing diagonal in each layer

OpenAI Codex. This is an exploratory extension of `CROSS_TEN.md` to a
factor that is no longer a pair of double cliques.

Let H have vertices 0 through 9. On `{0,1,2,3,4}` take `K5` minus one
edge among `{1,2,3,4}`. On `{9,5,6,7,8}` remove its image under the
involution

    0↔9, 1↔5, 2↔8, 3↔7, 4↔6.

Add the eight interface edges `{5+i,1+(i+d mod 4)}` for `i=0,...,3` and
`d=0,1`. This gives two symmetry classes: an adjacent pair of missing
within-layer edges, represented by `{1,2}` and `{5,8}`, or an opposite
pair, represented by `{1,3}` and `{5,7}`. Each factor has 26 edges, two
degree-four end hubs, and eight internal vertices of degree five or six.
The displayed involution swaps the ends and preserves both variants.

## Factor hypotheses

For every internal root 1 through 8, the exact check finds at least two
common neighbors for every nonadjacent vertex. At root 0, use near layer
`A=(2,3,4,1)` and far layer `B=(6,7,8,5)`. At root 9, use
`A=(5,6,7,8)` and `B=(2,3,4,1)`. In both cases the layers partition the
other eight vertices, each A vertex touches the root, each B vertex touches
the opposite hub, every B vertex touches its two consecutive A vertices,
and B_0 is universal within B. These are the `CrossFamily` alternatives
used by the existing rooted routing results.

## Exact order-ten replay

`two_hole_ten_certificate.py` replays both edge orbits. For each variant it
removes the corresponding two edges, checks the involution,
all nonend codegrees and both endpoint layer witnesses, then replays the
local rooted-fiber tests using the graph's actual adjacency. The unsolved
fiber counts for ceiling masses 5 through 9 are 180, 90, 36, 9, and 1.
It also checks 130 good-site sets, 3,240 three-donation relays, 1,000
two-donation relays and the single exceptional three-donation route, plus
27,544 boosted two-credit routes. The outside-route replay covers all nine
singleton sites, all eight nonroot pair sites with an adaptive near-root
choice, and all nine eight-site singleton supports. The exact scalar
frontier has no remaining profiles.

The script exited zero with Python for both edge orbits. Combining these
finite routes with the order-ten profile argument gives an informal
candidate proof that `Peb(H □ H)=100` for each resulting H. The lower bound is the all-but-target singleton
configuration on the 100 product vertices. The profile-to-product
reduction remains informal; no new Lean theorem certifies the full product
statement, and the standard project Python gate does not include this
supplemental script.

## Failed sparser variant

`wheel_ten_certificate.py` removes both diagonals from each K5 layer. Its
local, active-relay, adaptive outside and scalar replays pass, and the
nonend codegree condition remains true. The far four-cycle has no vertex
universal in that layer, however, so the endpoint `CrossLayers` witness
used in the rooted reduction fails. No product pebbling conclusion is
claimed for that graph.

## Screen for deleting two edges per layer

`multi_hole_ten_screen.py` tests all 15 choices of two deleted edges from
the internal K4 `{1,2,3,4}`, together with their images in the other layer.
Four patterns fail the required nonend codegree-two condition. The other
11 pass it, but only two also retain an endpoint `CrossLayers` witness:
`{2,3},{2,4}` and `{2,3},{3,4}` (and their involutive images).
Running the exact local-fiber enumeration on either survivor produces four
exceptional fiber pairs, rather than the two exceptional pairs handled by
the existing proof. Thus neither is covered by the current routing
certificate. This is an exact finite structural screen; it does not rule
out alternate local routing arguments or establish pebbling numbers for
these four-hole factors.

The two additional missing-site profiles are `{2}` and `{8}` for the
`{2,3},{2,4}` deletion pattern, and `{3}` and `{7}` for
`{2,3},{3,4}`. In each case the other two exceptional profiles are the
already known full-support and `{9}` cases. The script prints all four
exact stock pairs for both variants.

## Exact external-stock thresholds at the missing sites

`four_hole_threshold.py` studies a narrowly specified rescue route for
the six singleton-site exceptions (the four new profiles and the existing
`{9}` profile in each variant). Exact local pebbling shows that the near
fiber stock at the uncovered site is unsolvable with zero or one extra
pebble there, and solvable with two. Thus two cross-fiber arrivals at that
site suffice. The script then exhausts all legal moves inside the far
fiber and finds the least arbitrary external stock that lets it build four
pebbles at the matching site, enough to make those two arrivals.

The exact thresholds are 3 external pebbles for missing site 2, 1 for site
8, 3 for site 3, 1 for site 7, and 1 for each old site-9 exception. Every
one of the six cases has a unique minimal source multiset: `(2,2,2)`,
`(8,)`, `(3,3,3)`, `(7,)`, `(9,)`, and `(9,)`. In particular, the site-7
and site-8 exceptions are each one extra pebble away from a two-arrival
repair: their true far stocks already hold three at the uncovered site.
(An earlier version of `four_hole_threshold.py` mistakenly recorded the
solvable mass-8, ceiling-7 stock `(0,1,1,1,1,0,0,0,3,1)` for site 7,
yielding threshold 3 and 22 minimal multisets starting with `(1,2,7)`;
the actual unsolvable exception is `(0,1,1,0,0,0,1,3,1,0)` with mass 7
and ceiling 6.)
Using the unique minimum source multiset, the script also replays a full
conditional route for all six singleton-site exceptions.
The outer fiber has a pair at each listed source site; one pebble from each
pair enters the middle fiber at the matching site. The middle fiber builds
four at the uncovered site, sends two pebbles to the near fiber, and the
near fiber then reaches its root. For the new missing-site-8 case, the
outer pair at 8 augments the middle triple to four, and the near fiber
finishes by `8 -> 1 -> 0`. An additional exhaustive check tests all 92,378
stocks of mass 10 on each four-hole factor and verifies that each can reach
site 8. By monotonicity, any outer fiber with at least 10 pebbles can
supply the needed pebble to the middle fiber at site 8.

For the missing-site-7 case, the outer pair at `{7}` augments the middle
triple at 7 to four, and the near fiber finishes by `7 -> 3 -> 0`.
These are exact three-fiber routes under
their displayed outer-stock hypotheses. The research does not yet prove
that such stock is available in every product configuration or establish
a pebbling bound. Exact Python evidence, no Lean certification.

## Exact pebbling numbers of the two factor variants

The same checker exhausts all `C(19,9)=92,378` ten-pebble stocks for each
of the ten targets in each four-hole factor. Every stock reaches every
target, so the exact finite computation verifies `Peb(H) <= 10` for both
variants. For the reverse bound, placing one pebble on each of the other
nine vertices leaves no legal move and misses the target, so
`Peb(H) >= 10`. Thus both factors have pebbling number exactly 10 by the
exhaustive Python replay. The corresponding 1,847,560 target-stock checks
are recorded by `four_hole_threshold.py`. This factor result does not imply
`Peb(H □ H)=100`; the product upper bound remains unproved and the factor
enumeration is not Lean-certified.

## Four-hole order-ten certificate and rotatable-core audit

`four_hole_ten_certificate.py` replays the full order-ten finite certificate
for both 24-edge four-hole variants (`((2,3),(2,4))` and `((2,3),(3,4))`
plus their `FLIP` images). Both variants pass:

- Involution `FLIP`, internal nonend codegree `>= 2`, both endpoint
  `CrossLayers` witnesses, and connectivity of `H` and `H - {0}`.
- Exact unsolved fiber counts `{5: 187, 6: 91, 7: 36, 8: 9, 9: 1}` for
  `((2,3),(2,4))` and `{5: 185, 6: 91, 7: 36, 8: 9, 9: 1}` for
  `((2,3),(3,4))`, preserving good-site lower bounds and ceiling `>= 7`
  support connectivity/domination.
- Exactly four exceptional fiber pairs per variant (the full-support `(5,9)`
  pair plus three `(8,6)` singleton-site pairs) and unchanged non-exception
  deficit bounds `{14: 4, 15: 3, 16: 2}`.
- Explicit legal move-sequence replays for all 36 two-site donations and all
  9 single-site `+3` donations of the full-support `(5,9)` exception
  (including the `((2,3),(3,4))` site-7 relay
  `B: 7->5, 7->9, 9->6`, `BA: 5, 6`, `A: 5->2, 6->2, 2->0`).
- Explicit single-site `nonroot_pair` + `solves` replays for all six `(8,6)`
  exceptions: every site `1..9` succeeds with 1 pair for missing sites 8, 9
  (`v1`) and 7, 9 (`v2`); for missing site 2 (`v1`) and 3 (`v2`), five sites
  succeed with 1 pair and the other three (`{1,5,6}` / `{1,6,7}`) succeed
  with 2 pairs. At `k = 7, e >= 14` (`mass >= 38`), since `m` lies in `NEAR`,
  `r + a // 2 <= 7` implies `r + a <= 15`, leaving at least 23 pebbles across
  the 8 sites `{1..9} \ {m}` and hence at least 8 pairs there. If no 1-pair
  site holds a pair, pigeonhole forces at least `ceil(8/3) = 3 >= 2` pairs
  at one of the three 2-pair sites. Applying `reserve_pair_off_root` at most
  twice retains at least 5 >= 4 credits at the antipodal root.
- All 3,276 corner-boosted `(6+7, +3)` relays, all 1,002 `(a+b>=15, +2)`
  relays, and `a+b>=14 (+3)` (only exception: full-support `(5,9)`, closed
  explicitly at `s = 9`).
- `corner_ten_active.check()` (130 good-site sets, 0 longer relays, boosted
  caps `[8,5,4]`, 27,544 two-credit checks), `check_outside_routes()`,
  exact recomputed `fuel_table()` (0 diffs vs. base), and 0 remaining scalar
  frontier profiles under the four-rotation assumption.

### Rotatable `CrossCore` audit (important scope distinction)

The four-rotation core selection in `corner_ten_frontier.py` requires each
cyclic core `{t, A_i, A_{i+1}, B_i}` (`i = 0,1,2,3`) to be `TwoWays` at `t`
and to dominate the five remaining vertices (excluding `z`). An exact check
shows:

- `base_28`, `two_hole_adj` (`((1,2),(5,8))`), and **`((2,3),(3,4))`**
  (`v2_23_34`, deleted `((2,3),(3,4),(7,8),(6,7))`) have **all 4** valid
  dominating cyclic `CrossCore`s at both hubs `0` and `9`.
- `two_hole_diag` (`((1,3),(5,7))`) and **`((2,3),(2,4))`** (`v1_23_24`,
  deleted `((2,3),(2,4),(7,8),(6,8))`) have **only 2** opposite dominating
  cyclic `CrossCore`s (`{6,8}` at hub `0` for `two_hole_diag`; `{5,7}` at
  hub `0` for `v1_23_24`). Restricting the scalar frontier to two opposite
  rotations `(0,2)` leaves 11 surviving profiles at `k = 6,7` (e.g.
  `(6,16,42,29)`, `(7,18,46,29)`, `(7,20,50,39)`) and 191 at `k = 3` (even
  before filtering by `holes`, e.g. `e = 4, M = 18, Z = 0`).
- `wheel_24` (`((1,3),(2,4))` + flip) has **0** dominating 4-vertex
  `CrossCore`s at either hub.

Consequently, `((2,3),(3,4))` (`v2_23_34`) passes every finite certificate
and rotatable-core check for the informal order-ten candidate proof of
`Peb(H □ H) = 100` (with no new Lean certification of the finite Python
replays).

### Closing `two_hole_diag` and `v1_23_24` with true `<= 5`-vertex `CrossCore`s

`nonuniversal_core_ten_certificate.py` closes the rotatable-`CrossCore` gap
for both `two_hole_diag` (`((1,3),(5,7))`, 26 edges) and `v1_23_24`
(`((2,3),(2,4),(7,8),(6,8))`, 24 edges) using only genuine `CrossCore`s
satisfying the exact Lean `TwoWays` definition from `CodegreePartner.lean`
(`∀ i ≠ t, ¬ Adj i t → ∃ a ≠ b ∈ keep ∩ N(t), Adj a i ∧ Adj b i`):

- An earlier draft of `nonuniversal_core_ten_certificate.py` omitted the
  `& adj[t]` filter and falsely accepted non-`TwoWays` 4-vertex sets such
  as `(0,1,5,8)` (whose induced paw graph even fails `Peb(K_2 □ paw) <= 8`
  with 6 counterexamples). The fixed script enforces the exact Lean
  `TwoWays` condition and exhaustively verifies all minimal true
  `<= 5`-vertex `CrossCore`s at both hubs `0` and `9` (via `FLIP`).
- Both `two_hole_diag` and `v1_23_24` have exactly **6** minimal true
  `<= 5`-vertex `CrossCore`s at hub `0` (2 four-vertex + 4 five-vertex):
  - `two_hole_diag`: `(0,1,4,8)`, `(0,2,3,6)` plus `(0,1,2,3,5)`,
    `(0,1,2,4,5)`, `(0,1,3,4,7)`, `(0,2,3,4,7)`.
  - `v1_23_24`: `(0,1,2,5)`, `(0,3,4,7)` plus `(0,1,2,3,6)`,
    `(0,1,2,4,8)`, `(0,1,3,4,8)`, `(0,2,3,4,6)`.
- `CrossLayers` itself does not require a universal vertex in `B` (that
  hypothesis is only used in `CrossLayers.keep`), and the script checks
  `CrossLayers` directly at both hubs `0` and `9`.
- `wheel_24` (`((1,3),(2,4),(5,7),(6,8))`) is explicitly audited as having
  **0** true 4-vertex and **8** true 5-vertex `CrossCore`s at each hub
  (leaving 530 profiles at `k = 6,7`); it is **not** claimed closed.
- Both `two_hole_diag` and `v1_23_24` exit `0` across all checks:
  - Exact `Peb(wheel_24) = 10` (implying `Peb(two_hole_diag) = 10` by
    supergraph monotonicity; `Peb(v1_23_24) = 10` is verified in
    `four_hole_threshold.py`).
  - Exact `root = 0, L = 10, mass in 11..20, ¬two_at_root` classification
    directly on `wheel_24`, `two_hole_diag`, and `v1_23_24`: exactly 9
    stocks (`FULL_FAR + 2*e_v`), plus `root = 1, L = 10, ¬two_at_root`
    forces `ALL_ONES`, and explicit replay of `two_at_root(FULL_FAR + 3*e_9)`
    via the disjoint interface paths `(9,5),(5,1),(1,0)` and
    `(9,6),(6,2),(2,0)`.
  - `k = 3, e = 3`: `min_sav = 2` with exactly 37 equality cases per
    variant: 1 case `(1,1,1,1)` with `(10,10,10,10)/(9,9,9,9)` and 36 cases
    `(2,0,2,0)` (`two_hole_diag`) / `(0,2,0,2)` (`v1_23_24`) in which every
    0-credit far fiber has `L = 9` (`FULL_FAR`). Both close via
    `reserve_pair_off_root` leaving `>= 2` credits at hub `9`.
  - `k = 3, e >= 4`: all 9 distinct queries pass.
  - `k = 4, 5`: the 2 true 4-vertex `CrossCore`s cover every non-adjacent
    active credit pattern (either 2 zero pairs + 1 extra zero fiber, or
    1 zero pair + 1 active pair + 1 extra zero fiber, except the single
    2-active pair `{5,7}` / `{6,8}` where the 5th omitted vertex is an
    active far fiber `B`). All 45 profiles needing that extra-fiber bonus
    satisfy exact `k`-parameterized `res3 >= 4` and `pile >= 6`, so
    `L(B) = 10` (`B >= FULL_FAR + 3*e_9`) triggers `two_at_root(B)` plus
    4 remaining credits at hub `9`; hence `L(B) <= 9` and the `+1` bonus
    holds. All 9 `need_active_relay` profiles close (`fail2 = 0`,
    `fail3 = 9` all `FULL_NEAR`/`B >= FULL_FAR`).
  - `k = 6, 7`: 0 remaining profiles using the 6 minimal true
    `<= 5`-vertex `CrossCore`s.

Combined with the previously passed local, active-relay, outside-route, and
(for `v1_23_24`) four-hole exception certificates, `base_28`,
`two_hole_adj`, `two_hole_diag`, `v1_23_24`, and `v2_23_34` all pass every
finite check for the informal order-ten candidate proof of
`Peb(H □ H) = 100`. No Lean certification of these supplemental Python
replays exists yet.

## Complete 23/23 lattice closure: `diag2_20`, `twisted_wheel_24`, and `wheel_24`

An exact census of all `2^6 = 64` `FLIP`-symmetric within-layer edge-deletion
subgraphs of `base_28` finds exactly **23** satisfying internal nonend
codegree `>= 2` (`1` at 28 edges, `6` at 26, `11` at 24, `4` at 22, `1` at
20; `0` at 18 or 16). All 23 now pass complete exact order-ten Python
certificates for the informal candidate proof of `Peb(H □ H) = 100`
(no Lean certification yet):

### 1. `diag2_20` (20 edges, 4-regular) — covers 16/23 patterns

`diag2_twenty_certificate.py` certifies the unique edge-minimal
codegree-`>= 2` subgraph `diag2_20`, obtained by deleting the two 4-cycles
`((1,2),(1,4),(2,3),(3,4))` and `((5,6),(5,8),(6,7),(7,8))` (leaving the
opposite diagonals `(1,3),(2,4)` and `(5,7),(6,8)` joined by the 8-cycle
interface `1-5-2-6-3-7-4-8-1`). `diag2_20` is `{FLIP, cyc}`-transitive,
has all 4 cyclic 4-vertex true `CrossCore`s at both hubs, and is a spanning
subgraph of **16** of the 23 patterns: `base_28` (1), `two_hole_adj` orbit
(4), `v2_23_34` orbit (4), `twisted_wheel_24` orbit (`((1,2),(3,4))` and
`((1,4),(2,3))`, 2 — also directly verified with 2 classic exceptions),
the unique `C_4`-orbit `p4_22` of all four surviving 22-edge patterns (4),
and `diag2_20` itself (1). By spanning-subgraph monotonicity
(`Peb(H □ H) <= Peb(diag2_20 □ diag2_20)`), one certificate covers all 16:

- Exact `Peb(diag2_20) = 10` (`92,378 × 2` vertex orbits) and exact
  `root = 0, L = 10, mass in 11..20, ¬two_at_root` classification (9 stocks:
  `FULL_FAR + 2*e_v`).
- Exact unsolved fiber counts `{5: 198, 6: 94, 7: 36, 8: 9, 9: 1}`,
  connectivity/domination for `L >= 7`, and deficit bounds `{14: 4, 15: 3, 16: 2}`.
- Exactly 10 exceptional pairs: full-support `(5,9)` (all 36 two-site and
  9 single-site `+3` legal move sequences replayed, including 2-hop
  interface relays such as `(5,7) -> B:7->3->6, BA:5,6, A:5->2,6->2,2->0`)
  plus nine `(8,6)` singleton exceptions (`m ∈ {1..4}`: 5 one-pair / 3
  two-pair sites closing `k = 7, e >= 14` by pigeonhole; `m ∈ {5..9}`: all
  9 sites one-pair).
- Boosted relays: `3,384` `(6+7, +3)`, `1,008` `(a+b>=15, +2)`, and
  `a+b>=14 (+3)` (unique exception: full-support `(5,9)`).
- `corner_ten_active.check()` (130 good-site sets, 0 longer relays, caps
  `[8,5,4]`, 27,544 two-credit checks), `check_outside_routes()`,
  `fuel_table()` (0 diffs vs. base), and `corner_ten_frontier.check()` (0
  remaining profiles).

### 2. `two_hole_diag` and `v1_23_24` — cover 6/23 patterns

Closed by `nonuniversal_core_ten_certificate.py` (2 patterns + 4 patterns =
6/23) using their 6 minimal true `<= 5`-vertex `CrossCore`s. At `k = 5,
e ∈ {5, 6}`, reserving 1 off-root pair leaves `>= 4` credits at hub `9`,
yielding Rules 1 (`zero_L9 + near_L9`), 2 (`active + zero_L9`), and 3
(`active_L10 + near_L9`), which give `min_sv = 6 >= 6` (while the 16
four-core graphs already give `min_sv = 6 >= 6` from Rule 1 alone).

### 3. `wheel_24` (`((1,3),(2,4),(5,7),(6,8))`) — covers 1/23 pattern

`wheel_twentyfour_certificate.py` closes the 23rd and final pattern using
its 8 true 5-vertex `CrossCore`s plus two exact pair-delivery lemmas:

- **`TwoFullFar`**: exact thresholds
  `q9(L) = {0:16, 1:15, 2:13, 3:11, 4:9, 5:7, 6:5, 7:4, 8:4, 9:3}` (plus
  `q9(10) = 3`) and `q_gen(9) = 3, q_gen(8) = 4, q_gen(7) = 5` (plus
  `q_gen(10) = 3`), forbidding adjacent zero-credit (or `L = 10` active)
  far fibers when `q9(L_{i-1}) + q9(L_i) <= pile // 2` or
  `q_gen(L_{i-1}) + q_gen(L_i) <= pairs_off`.
- **`ActivePlusZero`**: when `c_0 = 1, c_1 = 0` and
  `credits_after_reserving_k(k, e, mass, pile, q9(L_1)) >= 2`, sending
  `q9(L_1)` corner pairs to `B_1` (`-> two_at_root -> 1 to (r, A_1)`) and
  the `>= 2` remaining credits at hub `9` to `B_0` (`-> 1 to (r, A_1)`)
  solves `(r, 0)`.

All stages exit `0`: `Peb(wheel_24) = 10`, `L = 10, ¬two_at_root`
(9 stocks), `local.check(FLIP)`, `active.check()`, `check_outside_routes()`,
`fuel_table()` (0 diffs), `k = 3, e = 3` (all 81 cases `< 3` closed via
`reserve_pair_off_root`), `k = 3, e >= 4` (all 9 queries passed with
`TwoFullFar`), `k = 5, e ∈ {5, 6}` (Rule 1' verified on all `L = 8` stocks
of mass `8, 9`; `min_sv = 6 >= 6`), `k = 4, 5` (0 remaining profiles), and
`k = 6, 7` (0 remaining profiles).

### 4. `fiber_gain` clique-free soundness audit (all 23/23 patterns)

`corner_twelve_frontier.fiber_gain` assumes the far layer `B` is a clique
when routing concentrated far pairs at `corner_pairs <= 1`. On non-clique
`B` layers, `(0,1,1,1,1,9,0,1,1,0)` actually reaches only `3` at root `0`
(not `fiber_gain = 4`) on `two_hole_adj`, `two_hole_diag`,
`twisted_wheel_24`, `wheel_24`, and `diag2_20` (and similarly at site `6`
on `v1_23_24` / `v2_23_34`). Replacing `fiber_gain` with an exact
clique-free lower bound (`clique_free_gain`, using zero edges inside `A` or
`B`):

- Across all `cp <= 9, fp <= 17`, discrepancies occur **only** at
  `cp <= 1` (`pile <= 3`), with `max (fg - cfg) = 1`.
- All `k = 4, 5` calls to `credits_after_reserving_k` have `pile >= 17`
  (`corner >= 8`), so `corner - 3 >= 5 >= 2`, where `clique_free_gain ==
  fiber_gain` identically.
- Re-checking the entire order-ten frontier with `clique_free_gain` leaves
  **29** profiles (`k ∈ {3, 4, 5}`, all at `pile ∈ {0, 1, 3}`). Under each
  graph's actual adjacency (all partitions of `fp`):
  - `two_hole_adj`, `two_hole_diag`, `twisted_wheel_24`, and `wheel_24`:
    **0 / 29** fail.
  - `v1_23_24` and `diag2_20`: **4** real concentrated stocks genuinely
    have `true_reach <= k`: `(4,5,23,1)`, `(4,5,24,1)`, `(5,7,27,1)`,
    `(5,7,28,1)` (plus a 5th `diag2_20` stock `(0,0,0,0,0,1,3,1,23,1)`
    verified to reach `6 > 5`). On both graphs, `q_gen(9,8,7) = (3,4,5)`
    holds exhaustively across all stocks and multisets; removing `3..5`
    pairs from the heavy site leaves `>= 2` credits (`rem_cr={3:3,4:2,5:2}`
    at `k=4`, `{3:4,4:3,5:3}` at `k=5`) and removing `1` leaves `res1 >= 4`.
    Thus `TwoFullFar` + `ActivePlusZero` + Rules 1 and 3 close all 4
    (`v1_23_24`: `min_sv = 7, 8, 8, 8`; `diag2_20`: `min_sv = 8, 9, 10, 10`).
- On `wheel_24`, re-running `k = 4, 5` (`pile >= 4`) with 100% clique-free
  `car_safe` in `ActivePlusZero` still gives **0** remaining profiles.

## Complete closure of all `625/625` arbitrary (non-symmetric) order-10 layer deletions

Expanding from the `2^6 = 64` `FLIP`-symmetric deletions to **all `2^12 = 4,096`
arbitrary** within-layer edge deletions of `base_28` (choosing `dA ⊆ E(A)`
and `dB ⊆ E(B)` independently):

- **Interface minimality**: Deleting any non-empty subset of `base_28`'s
  `8` cyclic interface edges breaks internal nonend codegree `>= 2`
  (`1/256` survives — only `base_28` itself).
- **Exact census**: Exactly **`625`** of the `4,096` graphs satisfy
  internal nonend codegree `>= 2` (`{20:1, 21:8, 22:38, 23:116, 24:211,
  25:172, 26:66, 27:12, 28:1}`). The `23` `FLIP`-symmetric graphs cover
  `307/625` by monotonicity, leaving `318` non-symmetric graphs.
- **`8` `Aut(base_28)` orbits**: The `44` inclusion-minimal graphs form
  just `8` orbits under `Aut(base_28) = D_4 × Z_2` (order `16`):
  - `#0` (`diag2_20`, 20E, orb `1`, span `256`) — closed in
    `diag2_twenty_certificate.py`.
  - `#7` (`wheel_24`, 24E, orb `1`, span `16`) — closed in
    `wheel_twentyfour_certificate.py`.
  - `#1..#6` (22–24E, `42` minimal graphs, `12` hub instances) — closed in
    `arbitrary_order_ten_certificate.py` (exact Python, not Lean-certified).
- **Verification of `#1..#6`**: All `12/12` hub instances passed
  `CrossFamily`, `min_deg_B >= 1`, `L = 10, ¬two_at_root` (`9` stocks),
  `local` good-site bounds & ceiling-`>= 7` connectivity/domination,
  full-support `(5,9)` (`36` two-site + `9` single-site `+3` donations),
  all `(8,6)` singleton exceptions (`m ∈ NEAR`, `len(two_pair - {m}) <= 3`),
  boosted relays, `active.check()`, `check_outside_routes()`,
  `fuel_table()` (`0` diffs vs. `base_28`), `q9 <= wheel_q9`,
  `q_gen <= {9:3,8:4,7:5}`, and `Rule 1'`. All `4/4` distinct `CrossCore`
  families (`(2,4)a`, `(4,0)`, `(0,8)`, `(2,4)b`) passed `k = 3, e = 3`,
  `k = 3, e >= 4`, `k = 4, 5`, `k = 6, 7`, and the `4` concentrated
  clique-free `cfg4` stocks (`min_sv = 8, 9, 10, 10`).

*(Note: `task-532` verified all `12/12` hubs and `task-546` verified all
`4/4` `CrossCore` families with `check_clique_free_extra_4` patched on
disk; the two phases were executed separately to avoid re-running the
10-minute 12-hub loop.)*
