# The one-pair descent fails at every valence

**Informal obstruction theorem.** For every p≥2 there is a normalized
univalent φ such that f=φᵖ is p-valent and for **every** pair
|u|,|v|≤1 the function

    g=(1−uz)(1−vz)f(z)/z

fails some Goodman inequality at parameter p−1. This disproves
the proposed universal descent criterion in lifting.md, including
its weaker formulation using only coefficient bounds on g.
It leaves the lifting theorem valid and does not give a
counterexample to the original Goodman conjecture.

## Two constraints on a descending pair

Suppose φ=z+a z²+… has a genuine double pole at 1. Then g has
leading term z^{p−1}. If it satisfies the lower rows, its absolute
coefficients are bounded by those of z^{p−1}/(1−z)^{2p−2}.
In particular its radial growth at 1 is at most order 2p−2.
The double pole forces both factors to vanish there, so u=v=1.
The very first lower inequality would then require

    |p a−2| ≤ 2(p−1).                                           (1)

We construct φ with the pole and the opposite strict inequality.

## Normalized slit maps fixing 1

Use K(z)=z/(1−z)². The Cayley map (1+z)/(1−z) sends the disk
to the right half-plane and 1+4K is its square. Thus K maps
conformally onto the plane slit along (−∞,−1/4]. For 0<t<1
define, with θ sufficiently close to zero,

    η=2 arcsin(sin(θ/2)/√t),
    ψ(z)=exp(−iη) K^{-1}(t K(exp(iθ)z)).

This is a univalent self-map of the disk fixing zero, since
contraction preserves the slit domain. It extends analytically
near 1 with ψ(1)=1 and nonzero derivative. Indeed for nonzero
θ with |sin(θ/2)|<√t the contracted boundary point is
−t/(4 sin²(θ/2))<−1/4, approached from the side with sign θ.
The inverse limit is exp(iη) by the boundary values of K.
The side follows from Im K(z) having the sign of Im z inside.
Both derivatives of K at the associated boundary points are
finite and nonzero. At θ=0 write the inverse as (W−1)/(W+1),
where W=√((1−z)²+4tz)/(1−z) has a simple pole at 1.

At zero the linear coefficient and normalized quadratic coefficient
are respectively

    ψ'(0)=t exp(i(θ−η)),      [z²]ψ/ψ'(0)=2(1−t) exp(iθ).

These follow by inversion of K=z+2z²+…. For a composition
H∘G fixing zero the normalized quadratic coefficient is that of
G plus G'(0) times that of H.

## Explicit bivalent example

Take θ₁=θ₂=π/3, t₁=1/2, t₂=101/400. Both satisfy the strict
sine condition. Then η₁=π/2 and cot(η₂/2)=1/10. Normalize
K∘ψ₂∘ψ₁ by dividing by its derivative at zero to give φ.
It is univalent and has the double pole. By the composition rule,

    a = exp(iπ/3) + (1/2) exp(iπ/6) (1−i/10).

Since exp(iπ/3)−1=exp(2iπ/3), one has |a−1|²=461/400>1.
This violates (1) for p=2.

## Arbitrary p by spreading the phase changes

Let N=6p. For i=1,…,N use t=1/4 in each ψᵢ and let

    θᵢ=ε dᵢ,    dᵢ=2^{i−1} [1−(i+1)/N].

For fixed p take ε sufficiently small for all the slit maps.
Normalize K∘ψ_N∘…∘ψ₁ by its derivative at zero. As before
the result is a univalent φ with a double pole at 1.

The composition rule expresses a/2 as a convex combination
of unit phases. The weights are wᵢ=3·4^{−i} and a final
weight 4^{−N}. The respective phase angles are

    θᵢ+Σ_{l<i}(θ_l−η_l),        Σ_{l≤N}(θ_l−η_l).

All vanish at ε=0. Since dη/dθ=2 there, the derivatives
of these angles with respect to ε at zero equal

    hᵢ=dᵢ−Σ_{l<i} d_l=1−2ⁱ/N,    h_final=−Σ_{l≤N}d_l=1.

This follows by summing the displayed dᵢ or induction. With
expectation taken over the indicated weights,

    μ=E[h]=1−3(1−2^{−N})/N>3/4,
    E[(h−1)²]=3/N,   Var(h)≤3/N.

Writing S=a/2, Taylor expansion of the finite sum gives
Re S=1−ε² E[h²]/2+o(ε²) and Im S=εμ+o(ε). Consequently

    |pS−1|²−(p−1)²
       = p ε² [ μ² − (p−1) Var(h) ] + o(ε²).

The bracket is larger than 9/16−1/2=1/16. Thus (1) fails
for every sufficiently small nonzero ε, as claimed. Finally
φᵖ has at most p preimages by injectivity of φ, and attains
p on sufficiently small nonzero values.

Run python3 -B research-campaign/goldman/descent_obstruction.py.
It verifies the exact bivalent scalar identities and 52 instances
of the phase and variance sums. The argument for arbitrary p is
analytic and informal. For each constructed f there is already a finite initial block of
lower inequalities with no common pair. Indeed the feasible pairs
for each block form nested closed subsets of the compact product of
unit disks. If all were nonempty their intersection would be
nonempty, contrary to the theorem. This does not rule out using
separate pairs for individual lower terms with appropriate control
of the resulting recombination.
