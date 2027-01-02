# Balanced cyclic interfaces of order fourteen

OpenAI Codex. Both factors have cyclic matchings with six near
and six far vertices and a clique on each far layer at the
chosen root. Use the right antipodal fiber notation `k,e,M,Z`
from the order-16 analysis. Here choose `k` to be the maximum
deliverable pile in that fiber. The bounds using the centered
construction continue to hold as their right sides increase
with `k`. This lets a stronger routing guarantee rule out a
profile by forcing more than `k` arrivals.

Rotation gives savings 4 for `k≤3`, 7 for `k=4,5`, and 9
for `k=6,7`. For piles of at least eight, match the omitted
right fibers along the alternating path, retaining a maximum
credit far vertex and leaving a zero-credit vertex unmatched
if possible. There are four matched pairs, each with at least
five forced holes from the six left triples. The mass caps
for zero, one and two far credits are 13, 17 and 23. The near
cap is 13 adjacent to a positive far credit when `k≥3`, and
also for any pair when `k≥4`. Otherwise the near cap is 17.
If the mass estimate gives no saving on a pair, use the
nonnegative saving from the earlier two-fiber gateway bound.
The exact cyclic enumeration gives aggregate savings
`5,13,13,17,17` for `k=3,4,5,6,7`, respectively.

At `k≥6,Z≥48`, each deleted near fiber has six empty sites
by the near rectangle route, so it saves four. Each of the
five deleted far fibers saves one, giving 21 in total. At
`Z≥56`, a pebble in the left-near and right-far rectangle
would also solve by a shortest path. Each such site can occur
at step three of a six-edge route, where its weight is eight.
The deleted far fibers therefore also save four each.

Apply the same odd-site analysis as at order sixteen. When
the number of sendable far pairs is at least six, a pair can
be shifted to any inactive odd far site while keeping the
donor active. The component formula applies after these
shifts. If there are fewer than six pairs, at most half the
number of even near sites can be active components with no
odd stock, since every active component has at least two
vertices. Summing the floors for these components and the
ceilings for the others gives the lower bound used in
`corner_fourteen.py`.

The exact scalar replay excludes 58 of 74 mass profiles by
forcing more than `k` arrivals. The 16 remaining profiles
are `(6,10,37)`, and the following with `k=7):

| Excess | Mass |
| ---: | --- |
| 10 | 35–41 |
| 11 | 37–41 |
| 12 | 39–41 |

All remaining profiles are in the lower-mass alternative
where the centered construction supplies no corner pile
bound. However, their excesses are all within the paired-fiber
savings for the corresponding `k`. A pile of at least eight
would therefore already solve under the matched-fiber argument.
The corner must have at most seven pebbles. Replaying the same
odd-stock budget with this cap gives at least eight arrivals
in every one of the last 16 profiles.

This closes the balanced order-14 cyclic case with the stated
clique hypotheses. The Python replay verifies the finite
arithmetic. The counting and routing reductions are informal.

## Clique-free closure of `C_6*` (spanning 64 order-14 factors)

`c_star_higher_orders.py` (exact Python, exit `0`, not Lean-certified)
verifies the clique-free member `C_6*` of the infinite `b`-regular family
`C_b*` (`n = 2b+2`, `|E| = b(b+1)`, `K_1 ∨ (K_b \\ C_b)` on each layer plus
`2b` cyclic interface edges; `C_6*` has `n = 14`, `42` edges, `6`-regular,
`{FLIP, CYC}`-transitive, `min_cod = 2`, all `6` cyclic 4-vertex true
`CrossCore`s at both hubs, and spans `2^6 = 64` `FLIP`-symmetric supergraphs
inside the double-clique `CrossCycle` graph):

- `C_6* - {0}` is `5`-vertex-connected (`min_deg = 5`), closing the
  `L = 12, mass <= 13, root = 0` pair-free consequence.
- Auditing `corner_fourteen.py` with the exact clique-free odd-fiber lower
  bound `cfg6` (zero within-layer edges in `A` or `B`) yields **20** extra
  profiles (all `pile ∈ {0,1,3}`, `k >= 5`, `pairs_off >= 7`).
- Universal Rules `1+2+3` (using `res1 >= 4, axis >= 1`) give `min_sv = 11`,
  closing `17/20` extra profiles; `PairOnFullNear` forbidding
  `(zero_far=12, near=12)` at `k = 7, e = 12` (`pairs_off >= 10, res2 >= 5`)
  gives `min_sv = 15 >= 12`, closing the remaining `3/20` profiles.
