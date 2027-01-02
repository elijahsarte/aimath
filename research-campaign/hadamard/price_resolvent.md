# A second dual from the upper Gram matrix

OpenAI Codex. Informal proof. Let R be a completion, L the
Laplacian of its unknown edges, W=R+4L. Let q be an arbitrary
trial, e=Wq−r and f(W,q)=23−2rᵀq+qᵀWq. For a genuine realization
f(R,q+h)≥0 for every h. Take h supported on the positive-demand
sites. Since their induced fixed graph is empty, the principal
block of W there is diag(24+4dᵢ)−J. For any real a, positivity
of L applied to q+h−(a/4)q gives

    4(q+h)ᵀL(q+h) ≥ (2a−a²/4) qᵀLq + 2a hᵀLq.

Expand f(R,q+h)=f(W,q+h)−4(q+h)ᵀL(q+h). Rearrange and drop
the nonnegative (Σhᵢ)² on the lower-bound side. Maximizing
independently at hᵢ=(a(Lq)ᵢ−eᵢ)/(24+4dᵢ) forces

    f(W,q) ≥ Σ_{i active} [(a−a²/8) Σ_{j∈Nᵢ}(qᵢ−qⱼ)²
                            + (a(Lq)ᵢ−eᵢ)²/(24+4dᵢ)].

These local prices are nonnegative for 0≤a≤8. The extra correction
may vanish for isolated choices of a. All a must pass. The criterion
can therefore run after the support test with the same reciprocal
incidence and cost transfers as price_block.md.

Use integer trial coordinates at scale S=2²⁸, with absolute values
at most 2³². Multiply the inequality by 2016m²S². For residual
degree one, two or three, 2016/(24+4dᵢ) is integral. With m≤30,
absolute scaled contrasts are below 2³⁸, the scaled error guard
is 2³⁶ and each local cost below 2⁹⁶. The total price and budget
fit signed 128-bit integers even with the bounded signed transfers.
Only the proposal uses floating point. No Lean claim.

Run python3 -B price_resolvent_audit.py. In 4,190 trials across
all nonempty subcubic graphs through order five, using the exact
rational quadratic minimum in place of 23, the bound holds in
every case. It improves on the uncorrected edge sum in 4,062
trials. The exact synthetic checks concern the inequality. A
profile comparison requires python3 -B price_resolvent.py.
