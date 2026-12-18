# Four exits without any distinctness of intermediates

OpenAI Codex. Informal prism criterion. Keep n sufficiency, root
eccentricity at most three and the five short paths hypothesis of
pair_cover.md. Suppose there are four distinct exits f such that
every far vertex with a unique shortest route at a different exit
has a far neighbor y adjacent to two different gateways having
only exit f. Neither y nor the two gateways need be fixed or
distinct across sources. Then 2n suffices above this root.

If f is exceptional, mark one donor per vacant far site as in
pair_cover.md, then choose any unmarked exceptional source outside
f. Such a source exists since E≥H+2. Its neighbor for f either
has a spare or has a marked donor. In the latter case if the
marked donor belongs to f, it cannot be used. To avoid this,
perform the marking only among the E−1 sources outside f, marking
whenever possible. There are still more than H sources. The price
and short suffix argument of pair_cover.md applies.

## Pooling at repeated intermediates

For a nonexceptional f write W for the sum of 2−J over exceptional
branches, where J is the number of shared tokens in that branch's
test. Keeping the half charge in detour_capacity.md gives
W≥2(H+2). There are at least W local tokens at exceptional emitters
since each receives at least two tokens. Every one has a unique
shortest path, since redirecting any local token to another gateway
of its branch would solve. All these tokens are absent from f's test.

Send these L local tokens to their respective intermediates. First
dispatch all pairs needed for f's direct test, frozen outputs and
the L sends. At y with t receipts and vacancy indicator d one
gets floor((t+1−d)/2) transfers, each assignable to either gateway
there. Each costs at most four, with one costing three when y is
occupied and receives anything. Thus 2q+H≥L≥W for the total q,
so q≥2. With R,m as in auxiliary_exits.md and b the indicator of a
frozen output blocking f, retaining W/2 in the charge gives

    2(m+1+H+2) ≤ 2R+W+2b.

Hence R+q+b≥m+3. This contradicts failure of the augmented test
both for b=0 and b=1. In particular **every** assignment of the
q transfers permits a delivery.

## Prices

An occupied exit permits delivery for nine, since only two gateway
units and the exit spare are needed. When h=6 and H=0 use a cheap
first transfer from any contributing intermediate, costing at most
eight in all. When h=6 and H>0 there is at most one vacancy beyond
the root, H and E. Each transfer therefore has an occupied gateway
choice, also sufficient.

All four exits must thus be empty. Let a be the minimum number
of vacant single-exit gateways in any of their branches. Then
h≥1+H+E+4+4a. Use a minimizing branch.

* If a=0, send two transfers to different occupied gateways. This
  costs ten, or at most nine if H=0 by using a first transfer.
  The latter is sufficient even at h=7.
* If a=1 then h≥11. For q=2 trace a solution at cost at most
  twelve (two units at four and two at two). For q≥3 each transfer
  has an occupied choice, so either two reach different occupied
  gateways or three reach the same one, costing at most thirteen.
* If a≥2 then h≥15. Even the full price sixteen suffices.

SharedOffers.lean proves the local count and global arithmetic
with the charge as hypothesis. shared_offers.py checks repeated
intermediate schedules and traces prices on finite ranges. The
selection and graph proof remain informal.
