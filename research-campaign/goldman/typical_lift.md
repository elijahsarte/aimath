# Typical real lifts at parameters two and three

**Informal theorem.** Take a probability distribution on real X in
[−2,2] and put

    φ(z)=E[z/(1−Xz+z²)].

Then f=c+φg obeys every Goodman row at parameter p in either case:

* p=2 and g obeys the parameter-one coefficient bounds.
* p=3, g obeys the parameter-two bounds and Var(X)≤2.

These conditions are sufficient without requiring φ or g to be
univalent. In particular the second lift includes every normalized
univalent φ with real coefficients, by the representation and area
argument below. The result is about real-coefficient lift factors.
The lower g may have complex coefficients. Rotating the variable
also allows rotated factors.

## Representation and moments

Write φ=z h, μ=E X, V=Var(X), δ=2−|μ|. Put U₀=1, U₁=X,
Uₙ₊₁=XUₙ−Uₙ₋₁. Then hₙ=E Uₙ and |hₙ|≤n+1 by writing
X=2 cos θ and summing exp(i(n−2s)θ) for s=0,…,n. We have

    ψ=1/h=1−μ z+(1−V)z²+…,
    E|X−μ|≤2δ,    V≤4−μ²≤4δ.

For the absolute deviation use the triangle inequality via the
endpoint closest to μ.

For normalized univalent real-coefficient φ, upper half-disk
points have positive image imaginary part by conjugate symmetry,
injectivity and the sign near zero. For 0<r<1 take the probability
law X=2 cos θ on 0<θ<π with density in θ equal to

    (2/π) sin θ Im φ(r exp(iθ))/r.

Sine orthogonality proves normalization and gives
E Uₙ=rⁿ [zⁿ⁺¹]φ. Take a weak subsequential limit as r increases
to one. Since Uₙ are polynomials on a compact interval this proves
the stated representation. The exterior univalent map 1/φ(1/w)
has coefficient 1−V at w⁻¹. The area bound gives |1−V|≤1:
indeed its simple image of |w|=R>1 encloses nonnegative area
π(R²−Σ_{l≥1} l |ψ_{l+1}|² R^{-2l}) by the boundary integral.
Let R decrease to one.

## Split the columns

Use the notation Dₚ(j,k), Cᵢ of reciprocal_budget.md. As there,
k=0 is immediate. At k≥1 it suffices to prove

    |Σ_{i=0}^k h_{j+k−i} ψᵢ| + Σ_{i=1}^k Cᵢ|ψᵢ| ≤ 2C₁+C₂.

For k=1 the first term is the modulus of

    E[(X−μ)Uⱼ] − h_{j−1}.

It is at most j+2δ(j+1). This suffices for j≥2 since C₂=j
and C₁≥Σ_{a=1}^j(j−a+1)(a+1)=j(j+1)(j+5)/6≥2(j+1).
Here the lower multiplier for index p−1 is a+1 at p=2 and
binom(a+3,3) at p=3. At j=1 the modulus is |V−1|, sufficient
because V≤4−μ²≤2+2δ and C₁≥2.

For k=2 necessarily p=3. The first term is the modulus of

    E[(X−μ)U_{j+1}] − V hⱼ.

It is at most (6j+8)δ. This suffices at j≥2 since |1−V|≤1 and
C₁≥6j+8. Indeed the first two lower weights for index one at
parameter two are 5 and 16, giving C₁≥5j+16(j−1).

At j=1 we have C₁=5, C₂=4. The residual simplifies to
T=E[(X−μ)²X]. Cauchy–Schwarz applied to X−μ and X(X−μ)−V
gives T²≤V(4V−V²). For V≤1 use |T|≤2V≤4(1−|1−V|).
For 1≤V≤2, V²(4−V) increases, so |T|≤2√2. The allowance is

    5δ+4(2−V) ≥ 5(2−√(4−V))+4(2−V) ≥ 5(2−√2)>2√2,

since the middle expression decreases on this interval. This
completes the lift. In particular all rows hold for P(φ) when
φ is normalized univalent with real coefficients and P is any
complex polynomial of degree at most three (using p=3, or p=2
for degree at most two).

Run python3 -B research-campaign/goldman/typical_lift.py.
It checks 300 budgets and 5340 moment cases exactly. No Lean claim.
The obstruction in lift_limits.md has nonreal coefficients.
