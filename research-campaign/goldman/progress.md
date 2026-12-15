# Goldman

## Prior session — informal, unchecked

Conditional on surface bracket interpretation. For primitive words of lengths m <= n, try n > m + 2R(Y) with R longest repeat. Align equal cyclic products by their shorter shift and use uniqueness of the remaining long factor. Check actual problem statement first.

## Correction and recovery

The surface-bracket idea is unrelated. The source Goodman/Core.lean asks for A. W. Goodman's coefficient inequality. For a series f(z) = Σ b_k z^k with b₀ = 0 representing an analytic function on the whole open unit disk having at most p distinct preimages of each value, prove

    |b_n| ≤ Σ_{k=1}^p D(p,k,n) |b_k|,  1 ≤ p < n,
    D(p,k,n) = 2k(n+p)! / [(p+k)!(p-k)!(n-p-1)!(n²-k²)].

The repository verification-status.json reports R103 Lean PASS, conjecture open. The R103 research note predates that gate. Existing results include the exact bridge variance identity and endpoint upper bound for the unnormalized moment difference, plus conditional restrictions on sextic third-coefficient violations. These do not supply an unrestricted analytic transfer from finite valence.

## Sharp normalized transport at fixed earlier mean

Informal proof. Fix p ≥ 2, m > n > p, integer r ≥ 0. Take the probability law P on x = k² proportional to x^r D(p,k,n)|b_k|. Exclude zero total mass, for which all unnormalized moments vanish. Let u be its mean and z the analogous mean at m. By the factorial formula, the later law is P reweighted by R(x) = (n²-x)/(m²-x) and renormalized.

For square nodes a < c bracketing u put

    G(a,c) = (u-a)(c-u)(R(a)-R(c)) / ((c-u)R(a)+(u-a)R(c)).

For consecutive squares a,c bracketing u we have

    G(a,c) ≤ u-z ≤ G(1,p²).

Indeed let v = u-G(a,c), the later mean of the two-point law on a,c with initial mean u. The chord L of h(x) = (x-v)R(x) through a,c satisfies L(u) = 0. Direct subtraction gives

    h(x)-L(x) = -(m²-n²)(m²-v)(x-a)(x-c) / [(m²-x)(m²-a)(m²-c)].

All nodes are outside the open interval for consecutive squares, hence E h ≤ 0. For the endpoint chord all nodes are inside the closed interval, hence E h ≥ 0. In either case E h = (z-v) E R. Equality requires all mass on the two chord nodes, which also suffices. This establishes sharpness for arbitrary coefficient magnitudes. Realizability of such extremal data by an analytic extremizer is a separate issue.

Exact Python evidence from `python3 -X utf8 research-campaign/goldman/transport.py` passed all 8,672 inputs for p from 2 through 6, nonzero magnitude vectors over {0,1,2}, n in {p+1,2p}, m-n in {1,5}, r in {0,2}. No new Lean verification. Publication pending on research/five-codex from remote main b865c15 and local recovery eb0b3b1.

Next derive the optimal mean-free cap and test whether observed means at two indices force stronger constraints at a third. Coefficient magnitudes alone lose the cancellations needed to connect the majorants back to valence.
