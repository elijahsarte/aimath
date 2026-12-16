# All Goodman rows with simple zero after a uniform small displacement

**Informal theorem.** Let p≥3. Suppose F is analytic and at most
p-valent in the unit disk with initial term zᵖ and |cₚ₊₁|≤p/10.
Let φ be a disk automorphism, |φ(0)|≤s=1/(20000p²). Then
f=F∘φ−F(φ(0)) satisfies all Goodman inequalities strictly. In fact

    |bₚ₊ⱼ| < .998 binom(j+2p−1,j) < |bₚ| binom(j+2p−1,j)

for j≥1. Every nonzero displacement gives a simple zero. Together
with displaced.md this covers a class of functions of order one
at every valence. There is still a nearby point of full ramification.

## Stability of the initial coefficients

By a source rotation take φ(z)=(a+z)/(1+conj(a)z). Use tenth.md
with short_fix.md so the coefficients of F are majorized by
P(z)=zᵖ/(1−z)^{2p}. At t=1/(20p) put T=(t+s)/(1−st).
For each N≥1,

    |b_N−c_N| tᴺ ≤ P(T)−P(t).

Indeed in expanding φ(z)^k remove the distinguished zᵏ from
the numerator times the constant in the denominator expansion.
Taking absolute values of all remaining terms at t gives at
most Tᵏ−tᵏ. Sum over k.

Let d=.0011. Direct substitution yields p(T/t−1)<d and
pT<.051. Thus 2pT/(1−T)<.11. On [t,T] we have

    P'(u)=p u^{p−1}(1−u)^{-2p}[1+2u/(1−u)]
          ≤ p t^{p−1} exp(d+.11) (1+.11).

Using exp(x)≤1/(1−x) separately gives
(P(T)−P(t))/tᵖ≤d(1+.11)/[(1−d)(1−.11)]<.002.
Hence |bₚ|>.998 and |bₚ₊₁|<.14p. Also
P'(s)/(p s^{p−1})<2 by 2ps/(1−s)<.001.
Consequently F'(a)≠0 for 0<|a|≤s by majorizing its higher
terms relative to the leading term.

## Transporting the finite comparisons

Write D=binom(j+2p−1,j), N=p+j. For 2≤j≤30p there is a radius
R≥1/p at which max |F|≤.99 D Rᴺ. For j≤p this follows from
short_fix.md with the strengthened constants checked in the
script. For p≤j≤30p use the three cones of tenth.md.
The .99 factor holds at the 18 base endpoints, persists by
log concavity and then by addition since .99²≤.99.

Take r=(R−s)/(1−Rs). Cauchy on F∘φ costs only (R/r)ᴺ,
at most 1/(1−Ns/R)≤1/(1−31/20000) by Bernoulli.
This keeps the upper bound strictly below .998 D.

## Transporting the tail comparison

For j≥30p take R=j/(j+2p−1), so R≥15/16. The proof in tenth.md
bounds not only the coefficient but the circle mean J(R) of |F|,

    J(R) ≤ .997 D Rᴺ.

Indeed J(R)=Rᵖ times the sum of squares called F(R) in tail.md.
The script checks the final two comparisons for p=3 and p≥4
in each growth range with the factor .997.

Use r as above. The Poisson majorant argument in displaced.md
gives |b_N|rᴺ≤J(R)(R+s)/(R−s). Here

    log(R/r) ≤ s(1−R²)/(R−s) ≤ 3s(1−R),
    log((R+s)/(R−s)) ≤ 2s/(R−s) ≤ 4s.

Since N(1−R)≤2p, the total cost is at most exp(10ps),
bounded by 1/(1−10/20000). The asserted .998 comparison follows.

Run python3 -B research-campaign/goldman/displacement_all.py.
The script checks the scalar estimates and reuses the earlier
derivative, integral and radial checks. No Lean proof.
