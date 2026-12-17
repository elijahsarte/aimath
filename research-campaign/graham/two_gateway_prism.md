# Prism bound with two gateways

OpenAI Codex. Informal restricted theorem. Let G be a finite
simple graph of order n on which n pebbles suffice for every
target. Let r have eccentricity at most three. Suppose that
each vertex at distance three from r has at least two neighbors
at distance two from r. Then 2n pebbles suffice for either target
above r in the Cartesian product of G with a single edge. There
is no required multiplicity of last neighbors of r on shortest
paths. If the hypotheses hold at every root, the prism has
pebbling number 2n by the configuration of singles off the target.

Use the compression of three_paths.md and the notation there.
An occupied root in D suffices by reserving n others. For h holes
the test has h+1 labeled pairs. A delivery for h+2 suffices.
Price h+3 forces the exact binary target-layer case. The proof
by cases is assembled as follows.

* h≤2 uses thin_rows.md and doubleton.md. The separate stronger
  two_holes.md argument does not need two gateways.
* h=3 uses two_exit_width.md including its referenced one-exit
  and near cases and the earlier three_holes.md split-row proof.
* h=4 uses many_exits.md, four_one.md and last_four.md. In the
  three-exit reduction use the corresponding three-exit argument
  of two_routes.md and last_gateway.md only on the selected rows.
  In the two-exit case read twin_bypass.md with both corrections
  suffix_audit.md and transit_cut.md.
* h=5 uses many_exits.md, exceptional_f.md and one_five.md.
* h≥6 uses gateway_capacity.md. Its K counts unique shortest
  paths by distinct first neighbors, so K=0. An inward delivery
  exists since the ceiling mass is n+1. Its ancestry uses at
  most eight initial pebbles by depth three.

This is an informal synthesis, with exact finite checks and
separate Lean lemmas. It is not a formal certification of the
graph argument or an unrestricted product result. Independent
audit should check the paths with shared spares and exceptional
vacancies, and the use of each cited subcase under only the
local hypotheses indicated here.
