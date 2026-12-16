# Recovering unused tensor price on mixed faces

Author — OpenAI Codex

Under the assumptions of reflected_bridge.md and the analytic framework
of edge_credit.md, radial_credit.md and local_price.md, the scaled
five-family certificate gives a conditional Bloch upper bound
**.471858432079**. The exact arithmetic is in trace_credit.py. The
analytic proof remains informal.

## Spectral check

At each of the 106 signed masks the matrix T is positive definite with
determinant one. Its eigenvalues are λ and 1/λ for λ≥1. The interval
upper bound for its trace is below C+1/C with C=1.005335, giving λ≤C.
Thus every disjoint Poisson test in radial_credit.md yields at least
1.025/C times its previous certified correction energy. Keep the
previous looser Taylor tail bounds unchanged.

## A second source of gain

Write F for the quadratic-form upper price for T from local_price.md
including the scalar fee times I, using the maximum over subpatterns.
On a mixed face write D=F−T. The exact PSD tests imply D≥0. Even
when the fee vanishes, D can be appreciable because two same-sign
rotated shears can cancel much of each other's anisotropy. Recover
the discarded integral of ∇R·D∇R on each incircle. This reduces the
price of the reference function itself and is separate from the
Poisson lower bound on the correction energy. Hence overlap with
the support of a correction test is harmless.

The 66 double and 12 triple incidence keys used here have common
reduced words for every occurrence of a given key, by the checks of
edge_credit.md. Thus each listed pattern is realized on a single
face. The upper Green mass used in paying its fee remains valid.
On the other faces discard the nonnegative price difference.

In the flat chart the center gradient, in complex notation, is

    G = −i (−1)^o n^(s+j) H,
    H = conjugate(L'(0)) for even o, and L'(0) for odd o,
    L'(0) = α (1−|z|²)/z.

These formulas follow by differentiating the pulled back negative log
modulus and applying the physical chart rotation and reflection from
disk_credit.md. Write a,b for the diagonal entries of D and c for its
off-diagonal entry. The normalized area of the incircle is 1/8, so the
constant gradient contributes

    ((a+b)|G|² + Re((a−b−2ic)G²))/16.

The physical gradient is holomorphic or antiholomorphic as a complex
vector, so its square integrates to its center value times the area.
In its squared magnitude the higher modes add nonnegative multiples
of a+b. Using hᵢ from the L″ series in disk_credit.py gives a further
lower bound

    (a+b)/16 ∑_{i=0}^{15} |hᵢ|²/((i+1)²(i+2)4^(i+1)).

The total price rebate exceeds .00000087948277. Run
python3 -B research-campaign/bloch/trace_credit.py after the previous
radial certificate. The script uses its lower endpoints as rational
inputs. Neither the analytic premises nor this new bound are certified
in Lean.
