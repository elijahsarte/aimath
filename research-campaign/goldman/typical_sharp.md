# Exact column threshold for lifting through real univalent factors

**Informal theorem.** For p≥3 fix 2≤k≤p−1 and write t=p−k.
For 0≤i≤k+1 set

    dᵢ=(t+i−1)/p · binom(2p,p−t−i+1).

In particular d_{k+1}=1. The following conditions are equivalent.

1. For every normalized real-coefficient univalent φ and analytic g
   satisfying the lower Goodman rows at p−1 such that f=φg has
   fₜ=1 and fₗ=0 at the other indices 1≤l≤p, every Goodman row
   holds at p for f.
2. The same assertion restricted to row p+1.
3. The finite integer inequality

       4 Σ_{i=3}^{k+1}(i−1)dᵢ ≤ d₁+4d₂

   holds.

The implication from 3 to 1 is typical_columns.md, which bounds
the contribution of this column independently of the other input
coefficients. In particular that proof also permits simultaneous
support on all passing columns. Clearly 1 implies 2.

## A simultaneous first-order extremizer

Take −2<X<2. The function

    H(z)=z(1−z)^{−1−X/2}(1+z)^{−1+X/2}

is starlike univalent in the disk. Indeed zH'/H=(1+Xz+z²)/(1−z²)
is a convex combination of (1±z)/(1∓z) with positive real part.
On each concentric circle the image argument increases strictly
by 2π in one turn, giving a simple polar graph. The argument
principle gives injectivity and starlikeness inside every circle.
For s≥0 let w=H⁻¹(exp(−s)H(z)), and put

    φₛ(z)=exp(s) w/(1−w)²,       ψ(z)=z/φₛ(z).

These are normalized univalent φₛ with real coefficients, since
w is an injective self-map and K(w)=w/(1−w)² is injective by
direct subtraction. Differentiating the defining equation gives

    ∂ₛ w = −w(1−w²)/(1+Xw+w²),
    (∂ₛ ψ)|_{s=0} = (2−X)z (1−z)²/(1+Xz+z²).

All differentiations may be taken coefficientwise since the local
inverse at zero is analytic and each coefficient depends analytically
on exp(−s). At s=0, ψ=(1−z)². At fixed i≥2 the coefficient of
zⁱ in z(1−z)²/(1+Xz+z²) tends to (−1)^{i−1}4(i−1)
as X tends to two. Its linear coefficient is always one.

For each φₛ take g to be the truncation through degree p−1
of z^{t−1}ψ(z), plus one term c zᵖ of modulus
Σ_{i=0}^k dᵢ |ψᵢ|. This polynomial satisfies every lower row,
saturating its first. Then φₛg agrees with zᵗ through degree p.
Its coefficient at p+1 is c−ψ_{k+1}. Choose the phase of c
to obtain the modulus

    M(s)=Σ_{i=0}^{k+1} dᵢ |ψᵢ|.

At zero this equals d₀+2d₁+d₂, exactly the target weight by
lifting.md. Here ψ₀=1 and d₀=0 for t=1 since the lower constant
term is not counted. For t>1 the fixed positive-index coefficient
g_{t−1}=1 contributes d₀.

The right derivative M'(0+) divided by 2−X tends to

    −d₁−4d₂+4 Σ_{i=3}^{k+1}(i−1)dᵢ

as X tends to two from below. The first two signs come from
ψ₁=−2, ψ₂=1 at s=0. All other absolute values start at zero.
If condition 3 fails, first choose X close enough to two, then s
small and positive. The row p+1 fails, proving necessity.

## Shape of the threshold

The ratio of consecutive weights indexed by l=t+i−1 is
(l+1)(p−l)/(l(p+l+1)). This decreases as l increases and
increases with p for fixed l. After division of condition 3 by
4d₂ the left side increases with k, and the right side decreases.
The passing columns form an initial segment, including columns
zero and one by the preceding work. All pass through p=4.
For every p≥5 the last column fails. Indeed t=1 fixes the
initial index, and condition 3 already fails at p=5,k=4.
Thus the largest p admitting unrestricted transfer with real
univalent factors on the lower coefficient cone is exactly four.

If k/p tends to x strictly between zero and one, each successive
ratio from the initial index tends to r=x/(2−x). All are
eventually bounded by a common geometric ratio less than one.
Dominated convergence gives the limiting left side minus right
side after division by 4d₂ as

    (1−r)^{−2}−2−1/(4r).

This increases strictly from negative to positive, so the largest
passing k divided by p tends to the unique zero in x, between
.556 and .557. These bounds are exact rational sign checks.

Run python3 -B research-campaign/goldman/typical_sharp.py.
It checks 1344 passing columns and 1002 failed columns through
p=70, finding an explicit rational X with positive one-sided
slope in each failed case. No Lean claim. As in lift_limits.md,
failure of the transfer concerns a coefficient cone. Neither
the lower polynomial nor the product is assumed to have bounded
valence at its corresponding parameter. This does not answer the
unrestricted Goodman conjecture.
