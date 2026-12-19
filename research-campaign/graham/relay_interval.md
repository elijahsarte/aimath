# All feasible quotas from three matching deficiencies

OpenAI Codex. Continue five_three.md. Allow any donor-to-relay
incidence with each relay usable once and supporting a nonempty
subset of A,B. Write k for the number of donors. For every
subset S of donors let N(S) be its neighboring relays, U the
relays supporting A and V those supporting B. Define

    a = max_S (|S|−|N(S) ∩ U|),
    b = max_S (|S|−|N(S) ∩ V|).

Both are nonnegative by the empty set. If Hall fails for the
whole incidence graph no split works. Otherwise the achievable
numbers of A receipts are exactly the integers in [b,k−a].
Indeed the two cut families in five_three.md with p A receipts
are precisely a≤k−p and b≤p. For maximizing sets S,T respectively,
the neighbors of their intersection lie in the union of
N(S) ∩ U and N(T) ∩ V. Hall therefore gives

    |S|+|T| ≤ k+|S∩T| ≤ k+|N(S)∩U|+|N(T)∩V|,

so a+b≤k. With upper capacities x,y for A,B the interval meets
the permitted range exactly when k≤x+y, a≤y and b≤x. In particular
this needs just three ordinary maximum matching computations:
the deficiencies are k minus the respective matching sizes by
the ordinary bipartite cut formula. This avoids enumerating
subsets or testing quotas individually in larger instances.

With five Z-only donors and a sixth donor assigned to B, the
fixed split is 3,2. If the sixth can choose either gateway then
the test is Hall plus a,b≤3. With six Z-only donors the split is
3,3. These applications assume the packed alternatives use two
common occupied gateways. Multiple available gateways at one
exit require a separate reduction.

RelayInterval.lean checks only the arithmetic of compatibility,
intervals and capacities with Lean 4.37.0-rc1 and warnings fatal.
The cut argument is informal. relay_interval.py compares the
interval with an independent dynamic program on used relay sets.
