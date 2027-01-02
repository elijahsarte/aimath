# Matching unserved sources through vacant far sites

OpenAI Codex. Informal extension of return_relay.md. Retain the
base, packing and served-site definitions there. For any two
**unserved** far sites with different unique exits, require that
they are adjacent or have a common far neighbor. Then 2n suffices
above the root. This permits arbitrarily many unserved exits.
Only the subgraph on unserved sites and their immediate far
neighbors needs the pair condition.

Use the W selected tokens on exceptional branches. Greedily pair
unserved tokens at different exits until at most one exit remains.
As each exit supplies at most two tokens, there are at most two
unmatched. The pairs use distinct tokens, even if some sites repeat.

## What failure implies at a pair

Let x,z be the two sources. If adjacent, send the x token through
the spare of z to z's emitter. This adds one unit to three for
price at most nine. Otherwise choose a common far neighbor y.
If occupied, use the spare there and at z. If empty but a third
selected token can reach y in one move, use the following rule.
If that token's own exit differs from z's, send it together with
x's token to y, then relay through z. Otherwise send it with z's
token and relay through x. Both sent tokens are external to the
destination branch. The destination source retains its initial
spare independently of all outgoing pairs in the branch test.

The price through y is at most 10+v−s, with v the vacancy
indicator of y and s the initial stock of the destination emitter.
To verify the budget, use the five paths from the opposite source
as in three_majorities.md. Besides the other exceptional exits,
ignore also the destination emitter if empty. It cannot be adjacent
to the opposite source, and any short path visiting it must then
pass through its own exit. This is one of the exceptional exits
already ignored. Thus h≥5+E+(1−s), sufficient since E≥2+H and
H≥v. The adjacent case uses the same budget.

## The remaining count

In failure each pair therefore has a vacant intermediate with no
third selected donor. These intermediates are distinct and none
can serve as the chosen intermediate of any served token. If
there are P pairs, pool the served tokens by return_relay.md
with at most H−P vacant intermediates. This gives

    W ≤ 2 + 2P + 2Q + 2(H−P),

so 2Q>T as required. The rest is local_offers.md. RelayPairs.lean
checks the budget and cancellation even with three unmatched
tokens. The graph argument is informal.
