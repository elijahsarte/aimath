# Degree ten without a far-distance assumption

OpenAI Codex. Informal prism theorem under the n sufficiency,
eccentricity and five-path assumptions of exit_threshold.md.
Degree at most ten suffices with no condition on pairs of sources.

Use the degree-ten boundary reduction there. There are two
exceptional exits with representatives x,z, no far holes and
eight ordinary exits, each offered by one of x,z through an
occupied far intermediate. Here h≥11. The doubled slack T is
zero since W≤2E=4. Thus every ordinary deficit d is zero and
every multi-exit gateway has a unit after frozen receipts.
Any frozen emitter contributes the full surplus two, hence
has stock three. Otherwise the global bound would be strict.

## The first transfer

Test an ordinary exit f by sending its representative's token
there. If a multi-exit gateway is offered, it already has a
unit. If it is an emitter the extra unit makes four. Otherwise
its new emission combines with a frozen block, an exit spare
or a preexisting ordinary output: without any of those R≤m,
contradicting zero deficit. Thus assume the offer is single-exit.

After this transfer the ordinary test must still fail, since
even four gateway units at three each fit the budget. With
block indicator b, failure implies R+1+2b≤m+2. Together with
zero deficit this forces b=J=0 and R+1=m+2. The exit is empty
and the augmented gateway stocks are three at a single emitter
and one elsewhere. Every additional receipt into this branch
therefore solves. A multi-exit gateway with f among its exits
would also suffice as a landing, since it has a unit and is
distinct from the ordinary emitter.

## A new source

The augmented emitter has at least two receipts, of which at
most one was the added transfer. Pick one original donor w.
Since J=0 it is local, with no multi-exit option. If it could
send to any other gateway in that branch, redirect it. Two
outputs result from stocks two and two. Thus w has a genuinely
unique shortest route with exit f.

Apply the five paths at w. At least four go first to a far
neighbor and then to a gateway other than its unique one, at
distinct exits. Choose any such path whose exit differs from f.
If that exit is exceptional, the w token gives a transfer to
an exceptional branch and solves. Otherwise use the first
transfer into that other ordinary branch, then the w transfer.
The w token was local at f and cannot have been used in this
other test. If the two transfers require the same intermediate
spare, w and the representative have a common occupied far
neighbor. Send w through it and the representative's spare to
the representative's exceptional emitter for price at most ten.
Otherwise both transfers coexist and solve. The same shortcut
works if the two sources are adjacent. Direct sends never use
the far spares required for horizontal relaying.

This contradicts the boundary case. TenBranches.lean checks the
tight capacity and original receipt inequalities. Exact Python
ten_branches.py enumerates 162 tight states and 1,050 second
arrivals. The graph theorem remains informal.
