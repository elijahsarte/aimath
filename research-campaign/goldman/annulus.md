# Eventual Goodman with lower vanishing order and nonzero roots

**Informal theorem, with exact scalar checks.** Let d≥1 and
p≥floor(3d/2)+3. Suppose f is analytic and at most p-valent in
the disk, has a zero of order p−d at zero, and has d further
zeros counted with multiplicity, each with modulus between .30
and .85 inclusive. Then all sufficiently late Goodman inequalities
are strict. In fact the single term from b_{p−d} eventually suffices.

## A sufficient condition in terms of root moduli

Apply shifted.md at w=0. The q=p zeros need not be distinct here.
The flux identity sums their multiplicities, and the Blaschke
product repeats the corresponding factors. The perturbation
argument excludes any further zero. Write a₁,…,a_d for the
nonzero roots in the rotated coordinate and rᵢ=|aᵢ|. Then
|c|=|b_{p−d}|/∏ rᵢ.

Suppose the normalized limsup T is positive. Complete squares
in hₙ in the exponent on the right side of (1) in shifted.md.
Writing Sₙ=Σᵢ aᵢⁿ, one has

    −pE/2 − Σᵢ Re h(aᵢ) ≤ Σ |Sₙ|²/(2pn)
      ≤ −d/(2p) Σᵢ log(1−rᵢ²).

The last step uses |Sₙ|²≤d Σᵢ rᵢ^{2n}. Since
L=h−2 log(1−z), this proves

    T / |b_{p−d}| ≤ ∏ᵢ [(1+rᵢ)²/rᵢ] (1−rᵢ²)^{−d/(2p)}.

The inequality is automatic when T=0. Hence a sufficient condition
is that the product be less than W=(1−d/p) binom(2p,d), by the
Goodman multiplier limit. This test also applies outside the
stated range of p and the annulus.

## Exact uniform comparison

The logarithm of the individual factor is convex on 0<r<1.
Indeed 1/r²−2/(1+r)²>0 and −log(1−r²) is convex. Thus only
the endpoints need checking. For fixed d the factor decreases
and W increases with p. For 1≤d<50 use the smallest permitted
p and raise the comparison of the dth power against W to the
positive integer power 2p.

For d≥50 use d/(2p)≤1/3. Both endpoint factors are then less
than 25/4 by cubing. Meanwhile W≥binom(3d,d)/3>(25/4)^d.
The latter comparison holds at d=50 and persists since the
successive ratio is 3(3d+1)(3d+2)/[(2d+1)(2d+2)], increasing
and already larger than 25/4 at 50.

Run python3 -B research-campaign/goldman/annulus.py for the
rational arithmetic checks. The analytic proof has no Lean
certification. No uniform starting index is provided.
