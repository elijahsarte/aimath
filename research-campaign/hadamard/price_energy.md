# Pricing and degree energy on exactly the same profile-14 lists

OpenAI Codex. Informal reduction and exact computation under the
binary two-center hypotheses at order 23 and 30 edges. Use the same
3,871 profile-14 neighbor lists as slot_energy.md. These occur in
the order of walk_even30.txt restricted to profile 14 and nonempty
opposite options from corner30.py. The labels of fixed30.md specify
the degree and center label of each of the 23 coordinates. On each
list enumerate all exceptional adjacencies up to the symmetry of
fixed30.py. Verify the fixed degrees and residual degrees, build
the Gram matrix before filling the residual graph, and apply the
existing pair_price.cpp test. A list can be discarded if no fixed
assignment survives. This is independent of the corner energy
criterion. Approximate arithmetic only proposes trial coordinates.
The exclusions use integer inequalities from pair_price.md,
sorted30.md and price30.md.

Run python3 -B price_energy.py. Two replays excluded 1,368 whole
lists, leaving 2,503. This is a list-level count for the already
known residual bound, not additional assignment eliminations
beyond that bound. It also does not assume disjointness from the
447 energy exclusions. To compute the intersection, append
--cross. Run the same --energy predicate from stub_exact.py only
on the lists discarded by pricing. These use the same record
order because corner_leaves.groups and corner_total.records take
the same profile and dual-option filter. Subtract the number
of energy successes in this subfamily from the previously verified
3,424 energy survivors. A list passing both may have two unrelated
witnesses and need not give a valid matrix.

The full --cross replay completed. Exactly 1,178 of the 1,368
price exclusions pass the energy test, so 190 fail both tests.
The four cells (pass both, pass energy only, pass price only,
fail both) have sizes (2246,1178,257,190). The count 2,246
is an upper bound even before requiring a common witness.
