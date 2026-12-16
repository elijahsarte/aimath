# A sharp Hilbert-space identity for coupled lifts

**Informal result.** This method uses no reality restriction. Normalize
a univalent φ on the disk by φ(0)=0 and φ'(0)=1. Put h=φ/z,
ψ=1/h, and let u be the local inverse of φ. For m≥1 write

    vᵢ=[X^{m+1}]u(X)ⁱ,      1≤i≤m+1.
    Qₘ(z)=(z−Σ_{d=1}^m [Xᵈ]u(X) φ(z)ᵈ)/φ(z)ᵐ.

Then Qₘ is analytic, and

    Σ_{i≥1}|[zⁱ]Qₘ|² ≤ Σ_{i=1}^{m+1}|vᵢ|².              (1)

Equality holds for Koebe. This controls the coupled tail and all
lower columns together, even without a small-derivative assumption.

## Proof by an exterior area integral

Let F(z)=1/φ(z). Define K and γ at the origin by

    K(z,w)=(1/z−1/w)/(F(z)−F(w)),
    log K(z,w)=Σ_{i,j≥1} γᵢⱼ zⁱ wʲ.

The formulas extend through the axes and diagonal. The matrix
Gᵢⱼ=√(ij)γᵢⱼ is contractive by the following Grunsky argument.
Define polynomials Aᵢ(Y) by

    −log(z(F(z)−Y))=Σ_{i≥1} Aᵢ(Y) zⁱ/i.

For Y=F(w), factoring out 1−z/w gives
Aᵢ(F(w))=w^{−i}+i Σ_{j≥1} γᵢⱼ wʲ. On |w|=r<1 the curve F(w)
is a simple clockwise boundary, by injectivity and its pole at
zero. The signed area integral after applying the polynomial
Σ xᵢ Aᵢ/√i for finitely supported x is nonpositive: it equals
the negative integral of the squared modulus of the polynomial's
derivative over the bounded component. Orthogonality therefore gives

    Σ_j |Σ_i xᵢ Gᵢⱼ|² r^{2j} ≤ Σ_i |xᵢ|² r^{−2i}.

The limit r↑1 proves the claim.

Even the coefficient matrix Kᵢⱼ of K itself, now with indices
starting at zero, is contractive. To verify this take the direct
sum over d≥0 of tensor powers G^{⊗d} (the zeroth is the scalar
one). This operator has norm at most one, by applying G to one
tensor index at a time. Embed index i as the vector with entry

    1/√(d! a₁ ⋯ a_d)

at each ordered positive d-tuple with sum i, using the empty
tuple for i=0. The vectors are orthogonal with squared norms one,
because the generating series for those norms is
exp(Σ zⁿ/n)=1/(1−z). Compressing the tensor operator by this
isometry gives precisely the coefficients of exp(log K).

Direct summation now gives

    Σ_{m≥0} Qₘ(z) Xᵐ = (z−u(X))/(1−X/φ(z))
                      = z u(X) K(z,u(X))/X,

where Q₀=z. This is an identity of formal power series after
cancellation. Thus [zⁱ]Qₘ=Σ_{l=1}^{m+1} K_{i−1,l−1} v_l,
giving (1). For Koebe, F(z)=1/z−2+z and K=1/(1−zw),
so the transform is the identity.

## A finite inverse-norm test at every even parameter

Consider f=P(φ)=z+O(z^{2m+1}) with deg P≤2m. Assume g, the
polynomial in φ obtained by dropping the terms of degree through m
in P and dividing by φᵐ, satisfies the Goodman inequalities at m.
For instance the preceding real-univalent polynomial results
give this when m≤6 and φ has real coefficients. Put

    Vᵢ=i/(m+1) binom(2m+2,m+1−i)   (1≤i≤m+1),
    Wᵢ=i/m binom(2m,m−i)           (1≤i≤m),
    Rₐ(i)=Dₘ(a,m−i)                (1≤i≤m).

Extend by zeros. A sufficient test for **every** Goodman row of f
at parameter 2m is

    ‖v‖² ≤ Cat(2m)² / Cat(2m−1) · ‖R₂‖²/(‖R₂‖²+1),     (2)

where Cat(s)=binom(2s,s)/(s+1). Relative to the squared norm
Cat(2m+1) at Koebe this asks for a deficit of only order 1/m².
Indeed the first ratio relative to Koebe is
1−6/[(2m+1)(8m+2)], and R₂(m)=binom(2m+1,2).
This sufficient test itself excludes Koebe, for which the signs
are known separately.

To see this, g agrees with Qₘ through degree m by the basis
normalization. For each a≥1 the lower inequalities, Cauchy–Schwarz
and (1) imply

    |g_{m+a}−[z^{m+a}]Qₘ| ≤ √(‖Rₐ‖²+1) · ‖v‖.

For Koebe, Lagrange inversion gives vᵢ=(−1)^{m+1−i} Vᵢ.
Thus the exact target charge at a is

    Sₐ=⟨V,Rₐ⟩ + [a=1].

Indeed the inverse-series truncation P at 2m has f=z+O(z^{2m+1}).
The lower g has coefficients alternating through m with the above
magnitudes, so the signed reciprocal formula of reciprocal.md
gives g_{m+a}=−⟨V,Rₐ⟩. The sole tail coefficient of Qₘ is
+1 at m+1. Convolving these charges against the coefficients of
(1−z)^{−2m} gives the exact Goodman target by the same signed
formula at 2m. In general |[z^j] hᵐ|≤[z^j](1−z)^{−2m} by
the univalent coefficient theorem, and f−z=φᵐ(g−Qₘ). It is
therefore sufficient to bound the last display's preceding
square-root estimate by Sₐ.

The Catalan identities

    ‖V‖²=Cat(2m+1),    ⟨V,W⟩=Cat(2m),    ‖W‖²=Cat(2m−1)

follow by splitting a Dyck path of semilength 2m+1, 2m, 2m−1
into pieces of lengths (2m+1,2m+1), (2m+1,2m−1),
(2m−1,2m−1), respectively. By reflecting a prefix up to the
first negative step, the counts ending at height 2i−1 after
2m+1 and 2m−1 steps are Vᵢ and Wᵢ.

At a=1, R₁ equals V on its support, so S₁=‖V‖²=‖R₁‖²+1.
For a≥2, both Rₐ/W and V/Rₐ are increasing coordinatewise
through index m by the factor 1/[(m+a)²−i²] in Rₐ/W and
the analogous expression at a=1. Apply the nonnegative covariance
inequality for two increasing functions with weights WᵢRₐ(i):

    ⟨V,Rₐ⟩ ⟨W,Rₐ⟩ ≥ ⟨V,W⟩ ‖Rₐ‖².

This inequality follows also by pairing the coordinate differences.
Use Cauchy–Schwarz on ⟨W,Rₐ⟩ and monotonicity ‖Rₐ‖≥‖R₂‖.
The resulting lower bound for Sₐ/√(‖Rₐ‖²+1) is precisely the
square root of the right side in (2).

Run python3 -B research-campaign/goldman/coupled_norm.py.
Exact checks cover 1500 charge comparisons and 960 formal
transform entries, including algebraic inputs for which no
analytic claim is made. This is an informal proof. It controls
one normalized column under a lower-row hypothesis, not the
unrestricted coefficient problem.
