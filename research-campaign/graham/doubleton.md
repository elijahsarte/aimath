# Resolving the repeated two-gateway row

OpenAI Codex. Informal lemma. In thin_rows.md the two-hole test
also holds when every far source has at least two gateways, with
no lower bound on the number of exits other than one.

In a failure with vacant exit z, follow the occupied path avoiding
z as in thin_rows.md. No such path can avoid all gateways, since
the remaining two rows could then choose different gateways. Let
a be the last gateway on one such path. For *every* row offering
a, the other two must be identical doubletons containing a. Since
this applies after reassigning the start of the suffix to either
of these two rows, all three rows equal {a,b}. Fix the suffix from
a to r, disjoint from z and b. It has occupied interior in D.

Two pairs via a,b solve for six, so reverse compression has at most
n+5, just one above D. If an extra pebble is available, relay it
to the first point of the suffix or {z,b}, using only spares until
then. If it reaches the suffix at a or later, continue to r. If
the spare at a was used, the three remaining pairs through b can
solve via z. At z the extra pebble only needs one pair via b,
and another via a takes the suffix. At b the extra pebble and
two more pairs give four there, enough via z, leaving one pair
for the suffix. Thus no extra pebble is present, B=D and T has
exactly four holes. These include r,z since two B pairs via a,b
give two at z.

If T has a spare at a source and at either gateway, transfer one
pair at that source and route to z via that gateway. Two more pairs
via a,b give the other arrival at z by vertical transfer. Therefore
either both gateways or all sources are vacant in T.

If both gateways are vacant, transfer one pair at a source to reach
a in T. One B pair via a and its spare can transfer there and start
the T suffix, entirely occupied internally. Otherwise all sources
are vacant. If a is also vacant, transfer two at a using all three
B pairs and the B spare. The suffix has no T holes internally as
the only fourth hole is the unique source. To ensure the latter
does not lie on the suffix, take the original detour from that
source, as in thin_rows.md.

Finally suppose a has a T spare. At most one hole w lies strictly
inside the T suffix, since the original path is simple and begins
at a vacant source. If none, one B pair at a and its spare transfer
one to a and solve. Otherwise send all three pairs to a in B, giving
four. Use two to transfer vertically and start along the T prefix
to w. Use two in B along the same prefix and transfer at w with
its B spare. These two arrivals start the remaining T suffix.
This works even when w is itself a second source since its spare
is separate from the initial pairs.

doubleton.py checks the finite spare calculations and the row
reassignment on up to five sites. The paths are treated informally.
