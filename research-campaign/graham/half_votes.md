# One strict and one weak majority

OpenAI Codex. Informal theorem with the base and packing hypotheses
of majority_offers.md. For each admissible multiset require one
strict majority and a second distinct exit receiving at least half
the votes. Then 2n suffices above the root. In particular each
source voting for strictly more than half of a fixed set of N≥2
exits suffices, including four among seven. Indeed at least one
column exceeds half by averaging. If every other column were
strictly below half, the sum would be less than (N+1)W/2, whereas
each row has at least (N+1)/2 votes.

Let L,M be the two vote counts in descending order. If M≥H+3,
the proof of two_majorities.md works unchanged. The exceptional
exclusion and two transfers only need H+3 votes each, and the
simultaneous deficit step only needs L+M>W.

Otherwise W=2H+4. Use only the first exit. It has at least H+3
votes, hence is nonexceptional and empty by the same arguments.
Its deficit is zero. In particular R+b≥m+1 with b the frozen
indicator. It is forced and has an emission even before transfers,
since otherwise R≤m. Write a for its initial gateway vacancies,
s for the indicator H=0. Folding gives h≥5+E+a.

For a=0 use price 10−s. For a≥2 use the direct emission bound
12−s. Both fit since E≥H+2. When a=1 we need price ten. If
every gateway is nonempty after direct receipts, use one transfer
to a nonemitting gateway among its two choices. Its existing unit
costs at most two. Together with the existing output this costs
at most ten. Otherwise the sole vacant gateway remained empty.
A frozen output would imply R≤m−1, impossible. Thus the sole
emitter must contribute at least three to R. It has stock three,
and every gateway other than it and the vacancy has stock one.
Send one transfer to a nonempty choice. If this is the emitter,
its four units cost at most ten, and otherwise the previous
two-output estimate applies.

HalfVotes.lean proves the arithmetic. Exact half_votes.py checks
588 one-transfer offers through eight gateways. Graph argument
informal. No claim about the unrestricted product.
