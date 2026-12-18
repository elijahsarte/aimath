# Four active columns with mixed direct choices

OpenAI Codex. Informal graph reduction with exact Python coverage.
Suppose the four nonroot holes in the five-hole test are exits.
Assume six far tokens whose available gateways are exactly four
distinct vertices, each with its own unique exit, covering all
four. Assume each single-gateway donor has three internally
disjoint short paths including its direct path. Exclude price
seven. Each column then has at most two direct incidences, counting
tokens separately. A singleton has two additional paths to
different columns, via distinct far intermediates, as in
five_network.md. Use only the direct choices for other tokens.

If all six rows are singletons apply five_network.py. Otherwise
there are seven or eight incidences. Sorting rows and permuting
columns gives six direct profiles. Within each equal singleton
group sort the two-element alternative sets. This results in
603 patterns. In five_mixed.py use the same quotient search as in
five_network.py. A class containing a source can merge with
another source only if their gateway sets agree. It can contain a
relay only if the source sees the relay's indicated gateway.
Negative entries are unused positions for nonsingleton rows.
They have no edges and never participate in a merge.

Of 603 patterns, 601 admit double delivery in every quotient.
The two residuals have identical direct rows A,A,B,B,C,CD.
The following table gives the alternatives for each singleton,
with identical choices for both occurrences of a repeated row.

| Pattern | A donors | B donors | C donor |
|---|---|---|---|
| 1 | BD | AD | AB |
| 2 | CD | CD | AB |

The script prints one failed quotient per unresolved pattern.
In the first witness the four D relay labels coincide. In the
second, the two A tokens share a source, as do the B tokens.
Their C relays all use the C source and the C donor uses the A
and B sources as relays. These witnesses concern only the selected
network. Additional edges, the opposite layer and base sufficiency
have yet to be exploited.

In either pattern C can supplement the two A or the two B tokens
for price eight. Thus failure forces the opposite layer to be
exactly the odd test and T binary with seven holes. They include
r and the exits of A,B by vertical transfer. This is a starting
point for the residual cases. No Lean promotion.

## Both residuals close through an unused gateway

OpenAI Codex. The CD donor can use C's spare to send a unit
back to the C donor. More explicitly let x be the C source,
z the CD source, and u,v the distinct far intermediates of x
to A,B. Send x's pair to u and then to A. Send z's pair to C,
use the spare there to reach x, use x's remaining spare to
reach v, and use its spare to reach B. Neither u nor v equals x.
The four direct tokens give two additional units at each of
A,B. Each now has four including its spare. No transit site
needs a second spare, even if it is another donor's source.

Exact five_return.py also finds a flow without branching for
both residuals after allowing unused gateways as unit transit
sites. The earlier restricted-network replays give unchanged
counts. Together these computations cover every profile under
the hypotheses at the start of this note. The lemma remains
informal, with no requirement on the graph beyond those stated.
