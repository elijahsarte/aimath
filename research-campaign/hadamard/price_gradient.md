# Gradient coupling and a positive series on the active subgraph

OpenAI Codex. Informal theorem continuing price_nearest.md. Write
P for the total of the resolvent prices before the nearest correction.
Put u=(1−a/4)q+h on active sites and δᵢⱼ=4(uᵢ−uⱼ), as there.
With D=diag(24+4dᵢ) and L the unknown-edge Laplacian on the
positive-demand sites, any genuine completion must satisfy

    f(W,q) ≥ P + Σᵢ [ Σ_{j∈Nᵢ} δᵢⱼ²/8 + (Σ_{j∈Nᵢ} δᵢⱼ)²/Dᵢ ].

The new square uses the signed sum of all incident differences.
In fact, there is a whole sequence of stronger necessary inequalities.
Let u₀=u and uₖ₊₁=4D⁻¹Luₖ. For any integer K≥1 one has

    f(W,q) ≥ P + 4 u₀ᵀLu₀ + Σ_{k=1}^K uₖᵀD uₖ
                             + Σ_{k=1}^{K−1} 4 uₖᵀLuₖ.

To see this, begin with the exact remainder f(R,q+h)+(Σh)²
after subtracting P and 4u₀ᵀLu₀. In the notation here every
correction is supported on active sites. At s=h the gradient of
F(s)=f(R,q+s)+(Σs)² is −8Lu₀. Indeed its half gradient on
those sites is e−4Lq+(D−4L)h = −4Lu₀. Its quadratic part
is D−4L. Adding u₁ to s changes F by

    −u₁ᵀD u₁ − 4 u₁ᵀLu₁,

and the new gradient is −8Lu₁. Repeat K times. All remaining
terms are nonnegative. One may even retain the last Laplacian
term. The first displayed inequality uses K=1 without it.
The series converges since D⁻¹/²4LD⁻¹/² has spectrum in [0,2/3]
by the degree bound dᵢ≤3 and the edge square inequality.
It exactly captures the improvement from minimizing F over
active corrections. Dropping the global square at the minimizer
can still leave an additional gain.

## Independent evaluation of a joint square

For each proposed star and any real t the coupled price beyond
the original P is at least

    −Dᵢ t² + Σⱼ min(δᵢⱼ²/8 + 2tδᵢⱼ),

by supporting the square of the sum and minimizing independently
over neighbor proposals containing i. The minimum at each neighbor
uses the nearest field to the original target shifted by 8t.
The function of t is concave as an infimum of concave functions.
Any finite selection suffices. price_gradient.hpp tries zero,
a trial given by the signed sum at zero divided by Dᵢ, and a
few bisections using supergradient signs. All choices are exact
integer trials in units 1/(2016mS), with a single floor after
maximization. No convergence assumption enters the rejection test.
The zero trial alone dominates the sum of the individually rounded
nearest prices.

Here |δ'|<2⁵⁶ in the scaled units and the initial signed sum
has magnitude below 3·2⁵⁶. Thus |t'|<2⁵³ throughout, including
the candidates for bisection. Signed products used to evaluate
the objective are below 2¹¹⁸. The new cost fits the prior
128-bit range even with bounded transfers.

Run python3 -B price_gradient_audit.py. The exact Python oracle
checks the inequality against full inverse values on all nonempty
subcubic graphs through five sites and checks the price screen
against the exact coupled optimum over all subcubic graphs through
six sites. All 2,038 optimum controls survive. Of the one-below
budgets 117 fail. These are different optima than the nearest
audit, which prices only separate edges. No profile count or Lean
claim. price_gradient.py implements the profile 14 replay.

The independent script python3 -B price_series.py tests five
successive telescoping steps and the exact limiting active minimum
by rational linear solves. All 838 nonempty subcubic graphs through
order five passed, with strict improvement from the first bound in
all 838 seeded trials and none yet at the limiting cost after five
steps. The full C++ translation unit in price_gradient.py compiled
under g++ with warnings fatal.
