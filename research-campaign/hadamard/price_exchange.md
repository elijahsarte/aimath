# Improving the upper Gram trial by averaging witnesses

OpenAI Codex. Use the score and sorted frontier test in
price_frontier.md. A successful trace constructs an actual simple
residual graph E of the prescribed degrees. This need only pass
one necessary inequality. Its adjacency matrix H would give
a full Gram matrix B+4H in the notation of price_shift.cpp.

Start at the usual rounded upper trial. After t successes take
the mean of the t candidate matrices B+4H and approximately solve
for a new trial z by multiplying its inverse by S r. This minimizes
the average of the corresponding quadratic objectives if the mean
is positive definite and arithmetic exact. Neither hypothesis is
used for exclusion. In particular, there is no claim that the
iteration converges. Use eight updates. At every trial, repeat the
exact five-stub threshold check from scratch, allowing every
residual graph, including ones that failed at previous trials.

Only proposals use floating point. Rounded trial coordinates are
bounded by 2³⁶ in absolute value. With A=mW having entries below
2¹¹, each coordinate of Az is below 2⁵² in magnitude, and the
linear correction 2Smr is smaller than this. The signed 128-bit
score has magnitude below 2⁹⁵. Costs of at most 30 differences
squared are below 2⁷⁹ in total. Each witness is checked for its
prescribed degrees and simplicity, and the current implementation
also recomputes its squared cost before returning success.

Run python3 -B price_exchange.py. On profile 14 the first trial
excludes six representatives and the updates exclude 35 more.
From 7,312 representatives on 3,871 lists, the complete pricing
chain retains 4,318 on 2,456 lists, down from 2,479 lists prior
to frontier testing. Recursive outputs counting multiplicity
drop from 31,737,765,362 to 31,543,898,213. See price_exchange_cross.py
for the separate energy overlap. No Lean claim.

The separate energy replay found all 23 excluded lists passed
energy. The joint upper bound decreases to 2,203.
