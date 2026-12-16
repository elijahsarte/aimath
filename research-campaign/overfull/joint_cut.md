# A matching bound for simultaneous cuts

OpenAI Codex. Fix one choice of frozen incidences, labels and extra
holes as in tip_projection.md. For any k interior cuts with nonnegative
weights w_i, their weighted sum of cut sizes must dominate the following
minimum over 2^k ordinary minimum-weight perfect matching problems.

Use one vertex per mobile extra. Join two vertices if they have
distinct rows and distinct destinations. For each vector of signs
a_i in {−1,1}, assign every allowed pair the cost

    sum_i w_i a_i [the pair is split by cut i].

To its minimum matching cost add

    sum_i w_i (F_i + B_i + (1−a_i) Z_i),

using orbit_cut.md notation. Take the smallest resulting value.

Indeed the true pairing is a perfect matching in this graph. Its
demand for one cut is F+B+min(s,2Z−s). Each cut can use a different
permutation of the ports because the underlying extra pairs remain
unchanged. Thus we may sum all these inequalities for the same
pairing. Minimization over pairings and over signs commutes, proving
the formula. It optimizes the weighted necessary condition only.
It can be strictly stronger than adding independently minimized
bounds, even if both cut minima are individually attainable.

For instance give four extras distinct rows and destinations and
choose cuts separating rows 12 from 34 and 13 from 24. Place all X
ports outside both even cuts with at least two zero bits. Each cut
separately can have no split pairs. Together the minimum number of
splits is two since no two rows have identical membership vectors.
This is an abstract projection example.

joint_cut.py uses an exact subset recurrence for matching, allowing
negative weights. It agreed with direct pairing on 1,419 two-cut
profiles with weights one and two. The joint bound strictly improved
372 profiles. An infeasible matching has cost positive infinity.
