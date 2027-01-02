# Failure of unrestricted univalent lifting

**Informal theorem.** For every p≥3, there is a normalized univalent
φ arbitrarily close to Koebe locally uniformly and a polynomial g
satisfying all lower Goodman rows at p−1 such that f=φg fails the
first Goodman row at p. This is an obstruction to a transfer theorem
for the entire coefficient cone. Neither p-valence of f nor
(p−1)-valence of g is claimed. The example does not refute Goodman.

## The univalent factor

Fix 0<ε≤1/100 and α=1−5ε². Put

    F(w)=w+α/w+iε/w²,
    φ(z)=1/(F(1/z)−F(1))=z/ψ(z),
    ψ(z)=1−(1+α+iε)z+αz²+iεz³.

F is injective on the unit circle. In fact replace α,ε throughout
F by A=sα,E=sε with 0≤s≤1. If two distinct points exp(i(t±δ))
have the same image, dividing their difference gives

    exp(2it)=A+2i E cos δ exp(−it).

For cos t=0 real parts contradict 1+A>2E. Otherwise imaginary
parts yield sin t=E cos δ. Real parts then yield
A=1−4E²cos²δ, impossible since A<1−4E².

Thus the boundary is a positively oriented Jordan curve, by
continuity from s=0. For any value off the boundary, the argument
principle on 1<|w|<R for sufficiently large R gives exactly zero
preimages inside the Jordan curve and one outside, counted in
the exterior |w|>1. No exterior point can map to the boundary by
openness. Hence φ is analytic and univalent on the disk,
including its simple zero at zero. Its limit as ε decreases to
zero is z/(1−z)².

## The failing row

Use D as in reciprocal_budget.md. For i=1,2 let U,V be respectively
the Goodman weights at lower parameter p−1, row p, index i.
Let W be the same weight for i=3 if p≥4 and set W=1 for p=3.
The target weight at parameter p, row p+1, index 1 is 2U+V by
lifting.md. At p=3, (U,V,W)=(5,4,1). For p≥4,

    V/U=2(p−1)/(p+2)≥1,    W/V=3(p−2)/(2(p+3))≥3/7.

Thus U+V≤9W. Define g to agree with ψ through degree p−1,
and set its only remaining coefficient at p to

    −i [ U(1+α) + Vα + (if p≥4 then Wε else 0) ].

This satisfies the lower row by |ψ₁|≥1+α and all later rows by
vanishing. But f=zg/ψ agrees with z through degree p and its
coefficient at p+1 is gₚ−ψₚ. Consequently

    |bₚ₊₁|=2U+V+Wε−5ε²(U+V)>2U+V.

The positive excess is linear in ε. The reciprocal derivative
budget in reciprocal_budget.md cannot be replaced uniformly by
any constant larger than four, even among normalized univalent
factors. Indeed Σ i|ψᵢ| tends to four from above.

Exact python3 -B research-campaign/goldman/lift_limits.py
checks 894 rational parameter choices. No Lean claim.
