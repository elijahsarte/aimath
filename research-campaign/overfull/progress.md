# Overfull

## Prior session — informal, unchecked

Contract tight odd sets. Each internal color misses one vertex. Seek extension on a multigraph with all parallel edges at the contracted vertex via Vizing fans and detachment. Full extension unresolved.

## Support-sensitive contraction

Basic.lean asks whether every simple graph of order n < 3Δ is Δ-edge-colorable iff every subset U spans at most Δ floor(|U|/2) edges. R87 reports 19/29 quintic profiles complete, five separate structural exclusions, and 243 historical Lean audit targets. R19 already gives the tight-set gluing equivalence. The prior general extension lead remains unresolved.

Informal theorem improving R20 in the dense palette regime. For a tight odd set with exterior order t ≥ 3, k ≥ t, c crossing edges and s exterior vertices incident to crossings, the quotient is k-colorable if

    k − c ≥ t − min(s, t/gcd(t,2)).

Label those s vertices first, starting at zero. Color every exterior edge by the label sum modulo t. This is proper and color 2i is absent at vertex i. Reserve one such color for a crossing at each of the first min(s,t/gcd(t,2)) vertices. The reserved colors are distinct by the period of doubling. Give the other crossings distinct colors from t through k−1. This proves the assertion even with a complete exterior. Restrict to the desired edges and glue by R19 if the interior is k-colorable. For odd t and all vertices carrying ports this needs zero deficiency. For even t repeated doubles prevent that argument.

Exact Python replay via python3 -X utf8 research-campaign/overfull/cyclic.py checked 32,537 sorted port profiles with complete exterior, 3 ≤ t ≤ 16 and t ≤ k ≤ 20. Of these 15,225 violate the earlier sufficient deficiency inequality. No new Lean claim. Next exploit holes in the exterior and unused labels. Publication blocked by GitHub integration HTTP 403, contents write required. Upstream main b865c15.
