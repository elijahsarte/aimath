# Two adjacent vacant sites on a five-step route

OpenAI Codex. Informal theorem. In relay_matching.md allow
far-layer distance at most **five** between nonflexible sources
with disjoint lists. All other hypotheses are unchanged.

## Two kinds of reserves

Start with W=2H+4+T labeled tokens at exceptional emitters as in
live_relays.md. Assign each token touching a vacant far site to
just one such vacancy. No vacancy can receive three assignments
by the three-donor argument there. For every vacancy receiving a
single assignment, discard also the remaining token, if any, of
that same own exit. Call the A vacancies receiving assignments
paid. At most 2A tokens were removed altogether. For any surviving
own exit, each paid vacancy now has a direct donor external to it.
Indeed a singleton assignment excluded its own exit. In a double
assignment both tokens cannot belong to a surviving exit since
at most two were selected per exit. Choices at different paid
vacancies use different tokens by construction.

Take one representative per surviving own exit, so
2N≥W−2A. All their far neighbors are occupied. Form one maximal
matching of representatives against the following two disjoint
sets of sites:

* the H−A unpaid vacant far sites, using distance two in the far
  layer as incidence;
* the Z still-empty multi-exit gateways, using listed access as
  in relay_matching.md.

If R representatives are matched to far sites and P to gateways,
R+P≤H−A+Z. Every unpaid vacancy at distance two from any
unmatched representative now has a reserved representative at
distance two, giving a receipt costing three. Keep only unmatched
representatives in the anchor argument. Their exceptional offers
are excluded as before, since all listed vacant multi-exit gateways
are matched. For Q assignments, N≤R+P+Q+1 suffices to force
2Q>D because D+2Z≤T. In DoubleMiddle.selection take the starting
count to be N+A and count A+R as far removals.

## Two internal vacancies

Consider two unmatched nonflexible sources x,z with disjoint lists.
As in distant_pair.md, h≥9+E+H≥11+2H. Take a shortest far path
of length L≤5. Only its at most two middle sites can be vacant,
since both endpoints have occupied neighborhoods. Supply each
vacancy using its direct donor external to z or its matched
representative. These are distinct labeled tokens, and neither
comes from z's exceptional branch. Direct donors need only their
pair. Each two-step donor needs a single spare in its neighborhood,
distinct from all other such spares and from the first and last
internal path sites.

The only possible remaining collision is with an occupied middle
site on a five-step path. If the spare of a matched donor is
there, this donor itself has an occupied path of length at most
three to one endpoint, going first to that occupied site and
then along the shorter side. The donor is from a different exit.
Relay it to that endpoint's emitter for total cost at most eleven,
including the three units from the endpoint test. This already
suffices. If a direct donor lies on the path, its pair can be
dispatched first, leaving the spare available.

Otherwise relay x's pair along the path through z to its emitter.
Every internal vacancy replaces a spare of cost one by a receipt
of cost at most three. With v such vacancies the total including
the three direct units at the emitter is at most 8+L+2v≤13+2H,
within h+2. This contradiction gives the pairwise overlap needed
for the unmatched representatives. Finish by relay_matching.md.

DoubleMiddle.lean checks the arithmetic. double_middle.py checks
2,379 assignment patterns with repeated tokens and the nine
middle-site price choices. The graph argument is informal.
