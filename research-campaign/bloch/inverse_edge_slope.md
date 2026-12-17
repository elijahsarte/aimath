# Endpoint slope and Hermite interpolation towards v=1

OpenAI Codex. Keep the analytic assumptions of inverse_quarter.md.
Let T=.4515 and t∈[3/8,17/40]. For a fixed final orientation take
the first ray as angle zero at v=1. Use the moving common rotation
β(1−v), with β independent of v, in the three-ray expression H.
Thus the second ray starts at −4 atan(t), the third at π and its
additional phase is 2 atan(tv)−2 atan(t). Write p₁,p₂,p₃ for the
three projection values at v=1, and A=(p₁+p₃)/2. We have A≥T
by the antipodal hypothesis. With x=t² put

    a=(1−x)/(4(1+x)), b=(1+x)/(4(1−x)),
    c=x/(1−x²), h=t/(1+x).

The derivatives of the weights at 1 are a, −b and c. Hence

    −H′(1)= b p₂ − a p₁ − c p₃ − h p₃′ + β A′.

Primes on p and A refer to angular derivatives. We seek numbers
0≤μ≤80 and .2≤β≤.55 giving a nonnegative uniform lower bound for

    S=−H′(1)+μ(A−T).

## Why this suffices

Put d=1−v and D=1/40. Interpolate H(1−d) at d=0,0,D, using
the derivative at zero. For any bound M on |H‴| we obtain

    H(1−d)−T ≥ (d/D)² (H(1−D)−T)
               + (1−d²/D²)(A−T) − d(1−d/D) H′(1)
               − M d²(D−d)/6.

Substitution of S≥0 leaves a coefficient at A−T equal to
(1−d/D)(1+d/D−dμ), nonnegative since μ≤2/D. Thus it suffices
that H(1−D)≥T+MD³/6. This treats the endpoint slope directly,
reducing the required margin on the last interior line to a
third-order loss.

A uniform bound M=20 suffices for the last two intervals. With
t₀=17/40 and X=t₀², the sum over rays of absolute weight
derivatives of order j=1,2,3 is bounded by

    W₁=1/(1−X)², W₂=2X W₁/(1−X), W₃=3X W₂/(1−X).

Indeed the first two weight derivatives at v have magnitudes
(1−x²)/(4(1±xv)²), and the third weight is their complement.
Differentiate twice more and sum absolute values. The first
three phase derivatives have absolute bounds g=.65, h₀=4t₀ X,
j₀=h₀(1+4X) by differentiating 2 atan(tv) and including β.
Use the absolute bounds of inverse_weighted_kernel.md and the
recentered projection and slope from inverse_slope_cover.md.
The product rule gives

    M ≤ P₀W₃ + 3P₁W₂g + 3W₁(P₁h₀+P₂g²)
        + P₁j₀ + 3P₂gh₀ + P₃g³.

## Finite comparison

The order k≥2 coefficient in S, up to the factor R^(k+1)/(k+1),
is

    b exp(−4ik atan(t))−a−(c+ikh)(−1)ᵏ
    + 1_{k even}(μ+ikβ).

The constant term is μ(R−T). Truncate at 100. Since a+b+c=2b<2
and h<1, a tail bound is (2+μ) times the primitive tail plus
(1+|β|) R times the derivative tail. The certificate uses the
same derivative sample rows, second coefficient disks and Parseval
penalty as inverse_stationary.py. Work at scale 10²⁴. Each
coordinate of a row feature has rounding error below 2k+1 units
by the fixed-point power estimate and one product rounding.
Summing with positive weights of total at most W, and accounting
for each subsequent floor and the objective floors, gives at most
(2k+1)W + number of rows + 3 units per coordinate. The modulus
error is at most twice this, plus one unit for integer square root.

Between consecutive values of t interpolate both μ and β affinely,
keeping the endpoint orientation fixed. The terms with μ and β
are then affine. Write q=−4/(1+t²) for the derivative of the
second phase. An upper bound on S″ in t is

    P₀(|a″|+|b″|+|c″|) + P₁(|2b′q+bq′|+|h″|)
        + 1.769 b q².

Here the last term uses only an upper bound on p″. The constant
centering of p cancels since b=a+c. Use rational interval
differentiation on each t interval. This is an informal analytic
argument with an exact rational finite comparison.

## Strip partition

Run inverse_edge_strip.py to reproduce the finite checks on the
reflected band and upper strips, including the two lower bounds
needed at v=39/40 for t in [3/8,17/40]. It supplements the previous
data with a new price at (3/40,4/5) and six prices at (j/40,39/40)
for 12≤j≤17. On [3/10,3/8] the earlier vertical continuation
argument succeeds with these prices. The two remaining direct
continuation estimates give only .4514363 and .4514002, but the
corresponding horizontal floors exceed .451582 and .451559,
enough to pay the Hermite loss 20/(6·40³). The lower rectangle
and first eight upper continuations pass with the previous caps.

Run inverse_edge_slope.py to verify the tangent bounds. The three
witnesses come from generate([17/40,2/5,3/8],18), using exact
fractions as inputs. They give lower bounds above .001171, .000570,
.002120, respectively. Both interpolated floors exceed .000026.
Thus the two runs together cover the entire upper region at .4515.
This leaves the interior cells as a separate comparison.
