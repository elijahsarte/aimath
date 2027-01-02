# Certified fixed-point Schur comparisons

OpenAI Codex. To screen a node of price_extend.py, build the
same integer matrix multiplied by 2^25. Eliminate in the same
order. After each positive pivot compute the Schur complement
by integer truncation of the rank-one quotient toward zero.
For a remaining dimension h subtract hI on the lower pass,
add hI on the upper pass.

Indeed each entry of the symmetric truncation error has
absolute value below one. Its quadratic form is bounded by
the square of the one-norm and hence by h times the squared
Euclidean norm. Thus the next lower matrix lies below the
exact Schur complement of the current matrix. A positive
definiteness certificate for the lower matrix proves positivity
of that exact complement, hence of its parent. Induction
backward certifies a lower run with all pivots positive.
Similarly if the original matrix is positive definite, every
upper pivot must be positive by forward induction. An upper
nonpositive pivot therefore certifies failure. The two tests
can leave a gap, resolved by the original exact Bareiss test.

For at most thirty edges and residual degrees at most four,
shift between zero and 24 million, the initial unscaled entries
are bounded by 5 billion even allowing every edge addition in
the same entry. Scaling leaves magnitudes below 2^60. After
each update check this bound again before narrowing or return
undecided. All intermediate products are below 2^120 and the
division uses a positive integer. The update fits signed 128
bits. C++ compilation uses a temporary directory only.

Run python3 -B price_bracket.py. Exact comparison against
Bareiss on every node at 9.672500 and 9.701300 matched all
631 and 544 decisions respectively. The audit retains the
standard fallback and always returns the Bareiss answer.
This is computational evidence with an informal proof of
the enclosure, separate from any Lean certification.
