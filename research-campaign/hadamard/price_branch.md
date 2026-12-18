# Exhausting one complete star in a restricted support

OpenAI Codex. Informal refinement after price_domains.md. At a
positive-demand vertex i let hᵢ count possible positive-demand
neighbors in the final allowed graph. Choose the vertex minimizing
binomial(hᵢ,dᵢ) among those with at most 24 choices. If none exists
the extra test makes no decision.

Enumerate every dᵢ-element neighbor set in its allowed row and
make all its edges fixed. Zero dᵢ, reduce each chosen neighbor
demand by one and reduce m by the number of added edges. First
require an exact realization on the old support restricted to the
new positive demands. At m=0 this is the only test. Otherwise apply
the ordinary conditioned pricing of pair_price.cpp and rerun the
restricted-domain lower price, with fresh trial and coefficients.
The positive-demand vertices still have no fixed edges among them
because every newly fixed edge has endpoint i. Thus the improved
diagonal proof remains applicable. Moreover previously excluded
edges remain unusable on every subcase of the same original test.
If all choices fail, there is no realization at the parent.

Run python3 -B price_branch_audit.py for agreement with direct
subgraph enumeration on all supports through order five. The
oracle compares the selected-star expansion followed by exact
support realization with exhaustive graph existence. It also checks
the changed fixed edges and demand vectors at every branch. Run
python3 -B price_branch.py for profile 14. No Lean claim.

The audit accepted 48,146 and rejected 89,398 support problems.
The exact profile 14 replay removed 58 further representatives
and 32 whole lists, saving 54,111,877 recursive outputs. The
remaining 3,850 representatives span 2,167 lists. Run python3 -B
price_branch_cross.py for the energy overlap. Twenty-seven of
the newly removed lists pass energy, so at most 1,953 lists
remain under the combined tests.
