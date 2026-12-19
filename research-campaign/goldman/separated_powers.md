# Separated powers with unrestricted amplitudes and univalent inner maps

OpenAI Codex. Informal theorem. Suppose 1≤k<p and write s=p−k.
Assume

    binom(2p,s)/binom(p+k,s) >
        s+2 − s(2k−1)/((p+k)(2p+1)).                         (1)

Then for arbitrary normalized univalent functions g and h in the
unit disk and arbitrary complex a,b, the function

    f = a g^k + b h^p

satisfies every Goodman inequality at p. If a is nonzero these
inequalities are strict. Here normalization means zero constant
and linear coefficient one. The proof uses only the univalent
coefficient theorem already used in reciprocal_budget.md.
Consequently g,h may also be any normalized series whose degree
j coefficients have magnitudes at most j. For independent maps
there is no valence assertion. If h=g then f is at most p-valent
unless constant, by the polynomial degree and univalence, and any
nonzero linear normalization may be absorbed in a,b. In particular
this removes the Koebe perturbation and annulus restrictions of
hook_complex.md in the range (1).

## The cancellation at degree p

Put H(q,n)=binom(n+q−1,n−q) for n≥q. This majorizes the
coefficient at n in the q-th power of either map by convolution
with the Koebe coefficients. The Goodman weights satisfy

    D(p,p,n) = H(p,n),
    D(p,k,n)/H(p,n) = (k/p) binom(2p,s) (n²−p²)/(n²−k²).

The ratio on the right increases for integer n≥p+1. On the
other hand H(k,n)/H(p,n) decreases since its adjacent ratio is
(n+k)(n+1−p)/((n+p)(n+1−k)). If C denotes coefficients of f,
then C_k=a and |b|≤|C_p|+|a|H(k,p), whence

    |C_n|/H(p,n) ≤ |C_p| + |C_k|(H(k,p)+H(k,n)/H(p,n)).

Thus it suffices to pay for the lower term using only column k
in the row p+1. Substituting H(k,p) and H(k,p+1) shows that
the required strict inequality is exactly (1). This leaves all
other lower coefficients unused.

A simple sufficient condition is s²≥2p log(s+2). Indeed the
binomial ratio is the product of (2p−j)/(2p−s−j) for 0≤j<s,
which is at least (1−s/(2p))^{−s} > exp(s²/(2p)).
In particular s≥sqrt(2p log(p+1)) suffices. This is a sufficient
range only. At p=1000 the exact test reaches k=906.

Run python3 -B separated_powers.py. The script checks 43420 exact
weight comparisons and the first-row algebra, plus eight finite
ranges of k. No Lean promotion.
