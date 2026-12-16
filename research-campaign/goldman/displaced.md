# Every bivalent row after moving the double zero

**Informal analytic theorem.** Let F(z)=z²+Σ cₙzⁿ be analytic and
at most bivalent in the disk with |c₃|≤1/50. Let φ be any disk
automorphism with |φ(0)|≤1/125. Then f=F∘φ−F(φ(0)) satisfies
every Goodman inequality strictly. In fact writing bₙ for its
coefficients,

    |b_N| < .99 binom(N+1,3) < |b₂| binom(N+1,3)    (N≥3).

For φ(0)≠0 the new function has order one. This covers lower
vanishing order without a polynomial or asymptotic restriction.

## Low coefficients

A source rotation lets φ=(a+z)/(1+conj(a)z), |a|≤s=1/125.
Apply near_gap.md with the correction short_fix.md, or dyadic.md
with that correction, to F. Thus |cₙ|≤binom(n+1,3) for n≥3.
Put P(z)=z²/(1−z)⁴, whose coefficients are these bounds. Then

    |F'(a)|≤P'(s),
    |F''(a)/2−1|≤H=P''(s)/2−1−12s+3s/50.

The correction uses the improved c₃ bound. Also P'(s)<4s so
|F'(a)−2a|≤|a|(P'(s)/s−2)<2|a| when a≠0. The chain rule gives

    |b₂| ≥ (1−s²)²(1−H)−s P'(s) > .99.

## Direct comparisons for N≤32

At each radius R in displaced.py use the area bound of near_gap.md
with δ=.01, giving max |F|≤R² E² for E=(1−B)^{-2/λ}.
On |z|≤r=(R−s)/(1−Rs) we have |φ(z)|≤R. Therefore Cauchy on
F∘φ gives |b_N|≤r^{-N} R² E². The script checks the strict .99
comparison at every N from 3 through 32 with directed rounding.

## Poisson comparison for N≥33

Write J(R) for the circle mean of |F|. For .5≤R<1 the integral
comparison from two_thirds.md gives

    J(R)≤(2C/3)(1−R)^{−3} [1+4(1−R)³] / 1.08,

where C=.28 up to .999 and .334 afterwards. Indeed reducing
δ from .03 to .01 reduces the upper bounds for U by .04, hence
those for the squared maximum by a factor exp(−.08)≤1/1.08.
This scaling applies to both the initial value and the integrated
bound for J.

Take r=N/(N+3), R=(r+s)/(1+rs). The Poisson extension on the
R-disk of |F| on its boundary dominates |F| by subharmonicity.
Its composition with φ is harmonic inside |z|<r and continuous
on the closure. The circle mean of the majorant equals its
value at φ(0), at most J(R)(R+s)/(R−s). Consequently

    |b_N| rᴺ ≤ J(R)(r+s)/(r−s).

Use (1−r)/(1−R)≤(1+s)/(1−s). It suffices to check

    C [(r+s)/(r−s)] [(1+s)/(1−s)]³ [1+4(1−r)³]
      < .99 · 1.08 · W(N),

with W as in double_tail.md. The left side decreases for fixed C
and W increases. Use C=.28 from N=33 through 2900, as even at
2900 the image radius is below .999. Use C=.334 from N=2900
onwards. Both comparisons pass in exact arithmetic.

Run python3 -B research-campaign/goldman/displaced.py. This checks
the new comparisons and the earlier 567 radial cells. The argument
is not Lean-certified. General bivalent functions need not admit
the required nearby critical point with the specified normalization.
