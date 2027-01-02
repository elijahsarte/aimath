# Two alternate routes suffice for large hole counts

OpenAI Codex. Informal strengthening of the long-test portion of
branch_growth.md. For h≥10 at a root of eccentricity at most
three, the odd test of mass n+h+2 admits a delivery of price at
most twelve under this local assumption alone: for each far site
with a unique shortest path through gateway g, there are two
distinct far neighbors through which one can reach two distinct
gateways other than g, one per neighbor. These gateways need
not have distinct exits. This does not address h below ten.
The five-path theorem in branch_growth.md retains its own
assumptions for handling those cases.

In the proof there, start immediately at the adaptive tests.
An inward solution costs at most eight. Otherwise keep the
same donor generation and separation. Separation costs at most
eleven for a pair, twelve for three touching a vacancy. Skip
the invocation of relay_matching.md and the disjoint list
count. Take just the two specified routes per active source.
No use of disjointness of final exits is needed since the point
rule explicitly permits two offers at one label. Within a row,
distinct intermediates limit loss at a vacancy to one, and
distinct gateways limit loss at a frozen emitter to one. All
other deliveries in that argument trace at most four units at
price at most three each. Thus the entire counting contradiction
works with the stated price and hypothesis.

GrowthSum.lean proves the finite incidence count in a single
theorem. A indexes unmatched donors, B the exits. r counts
remaining distinct routes and loss counts unavailable routes.
The terminal inequality is assumed per exit, and extra allows
two points on every appended branch. The theorem does not
formalize how these data are extracted from the graph.

parent_overlap.py checks the appended-branch two-point bound
independently for an emitter, two single-exit nonemitters, two
empty multi-exit gateways, one occupied multi-exit gateway and
five labeled sources. Enumerate injective reserve assignments.
For each remaining proposal, test both using and omitting the
parent transfer where disjoint, subtracting the donor's original
receipt if diverted. Of 186 local patterns, 16 allow two proposals
to survive this test. Thus a one-point cap would need additional
information. The finite test is not a realizability claim.
