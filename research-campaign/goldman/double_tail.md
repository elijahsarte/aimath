# The bivalent analytic tail when b₃ vanishes

**Informal proof.** Suppose f is at most bivalent, analytic on the open disk, with f=z²+Σ_{N≥4} b_N zᴺ. Then all Goodman's inequalities are strict. This extends the tail argument to p=2. Together with tail.md and cones.md this covers every p≥2 with a saturated zero and vanishing coefficient at p+1.

## Optimizing the square completion

Use g,L,M,U,t and the averaged moments mₙ in tail.md. Adding β/2 times the averaged energy slack for any β>0 gives

    U(r) ≤ X/β+Y+βZ,  hence U(r)≤Y+2√(XZ),
    X=Σ_{n≥2} r^{2n}/(2n m₂ₙ) = Σ t q²/(1−q²),
    Y=Σ_{n≥2} rⁿ mₙ/(n m₂ₙ) = Σ 2q/[n(1+q)],
    Z=Σ_{n≥2} mₙ²/(2n m₂ₙ) = Σ (1−q)/[tn²(1+q)],

where q=rⁿ. Indeed the completed term is (rⁿ+βmₙ)²/(2βn m₂ₙ), and one minimizes the sum over β after the same dominated limit. This improves the multiplier-one estimate at finite radii.

The required bounds are

    M(r)²/r ≤ C(1−r)^{−4},
    C=3/10 for 1/2≤r≤999/1000,   C=323/1000 for 999/1000≤r<1.

For the second bound, tail.md gives U(r)≤−2 log(1−r)−0.568. For the first, U(r) is nondecreasing by maximum modulus on g(z)/z. On a cell [a,b] it thus suffices to verify

    2(Y(b)+2√(X(b)Z(b))) < log(3/[10b(1−a)⁴]).

The script double_tail.py checks 308 adjacent closed cells. For the first N=ceil(10/(1−b)) summands use fixed-point outward enclosures. For the tails use respectively

    t b^{2N}/[(1−b^{2N})(1−b²)],     2bᴺ/[N(1−b)],     1/(tN).

The first two follow by a geometric series and the third by integrating x^{−2}. Logarithms are bounded below by range reduction by powers of two and the first twenty positive terms of twice the arctanh series at (x−1)/(x+1), 1≤x≤2. Subtract such lower bounds from upper bounds on multiples of log 2 for the reverse direction.

## Coefficient comparison

Write B(r) for the circle mean of |g|². By tail.md, B'(r)≤2M(r)²/r. Since B(1/2)≤M(1/2)²≤12/5, integration from 1/2 gives, with C chosen at the final radius,

    |b_N| rᴺ ≤ B(r) ≤ 4/5 + (2C/3)(1−r)^{−3}.

The first inequality uses |f|=|g|². Now take r=N/(N+3). The desired multiplier is binom(N+1,3). Its product with (3/2)rᴺ(1−r)³ equals

    W(N)=(27/4)(1−1/N²)(1+3/N)^{−(N+3)}.

This increases with N since the derivative of (N+3)log(1+3/N) is log(1+3/N)−3/N<0. Offsets up to 56 were handled in cones.md. For N≥59 and N≤2997 the exact comparison at N=59 gives W(N)>3/10+(6/5)(1−r)³. For N≥2997 use W(2997)>323/1000+(6/5)10^{−9}. This proves the strict inequality for every remaining N. Neither the analytic argument nor the exact checks constitute Lean verification.
