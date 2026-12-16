# All Goodman rows for rational functions of an inverse Joukowski coordinate

**Informal theorem with exact kernel checks.** Let |τ|≤1 and
J(z)=z/(1+τz²). Let R be a nonconstant rational function of degree
at most p, p≥1. If f=R∘J is analytic on the open disk, all its
Goodman inequalities hold. No coefficient, root radius, or
derivative hypothesis is needed.

If equality holds at any index n>p, then for a unit complex α,
f is a polynomial of degree at most p in Kα=z/(1−αz)².
The nonzero numbers (−1)ᵏ αᵏ b_{p−k}, 0≤k<p, all have the same
argument. Conversely for such a polynomial with these phases every
row is an equality. In particular within this family one equality
forces all rows to be equalities.

J is injective since equal values at z,w give (z−w)(1−τzw)=0.
Thus the assumed functions are at most p-valent. For τ=0 this
includes every rational function of degree at most p analytic on
the disk. For τ≠0 the composite may have rational degree 2p.

## Reciprocal pairs

Write R in reduced form with denominator 1 at zero, subtract a
constant so that f(0)=0, and multiply numerator and denominator
of the composite by (1+τz²)ᵖ. Each resulting polynomial N and Q
has degree at most 2p and satisfies

    N_{p+h}=τʰ N_{p−h},   Q_{p+h}=τʰ Q_{p−h}    (0≤h≤p),

as seen on each basis polynomial zᵈ(1+τz²)^{p−d}. Factoring
the denominator of R into linear factors and including the
remaining powers of 1+τz² gives

    Q(z)=∏_{i=1}^p (1−uᵢ z)(1−vᵢ z),    uᵢ vᵢ=τ.

Every |uᵢ|,|vᵢ|≤1. A zero of Q inside the disk would give a
pole of R at a finite value of J where the reduced numerator
is nonzero. This also handles padded factors and τ=0.

## The reflected kernel

Put A=1/Q and write coefficients by subscripts. From N=Qf,
the first p+1 coefficients of f determine N through the
reciprocity relation. From f=AN we obtain

    bₚ₊ⱼ = Σ_{k=0}^p (−1)ᵏ Fₚ(j,k) b_{p−k},
    (−1)ᵏ Fₚ(j,k)
      = Σ_{i=0}^k Qᵢ A_{j+k−i}
        + Σ_{i=1}^{min(j,k)} τⁱ Q_{k−i} A_{j−i}.

The k=p column vanishes identically for j≥1. Indeed input f=1
with N=Q satisfies the same reconstruction, has b₀=1 and all
other coefficients zero. This observation permits induction
right up to the last needed column k=p−1.

Use the displayed formula to extend Fₚ to all k≥0 and form
Fₚ(x,y)=Σ_{j≥1,k≥0} Fₚ(j,k)x^{j−1} yᵏ. The first sum gives
the divided difference in euler_kernel.md with y negated.
Summing the second geometric series yields

    Fₚ(x,y) = [Sₚ−1]/(x+y) − τ y Sₚ/(1+τxy),
    Sₚ=Q(−y)/Q(x).

With u,v the last pair, σ=u+v, set
D(x)=(1−ux)(1−vx). Since Sₚ/S_{p−1}=(1+σy+τy²)/D(x),

    Fₚ = [(1+σy+τy²)/D(x)] F_{p−1} + [σ+τ(y−x)]/D(x).

Let hₘ=Σ_{a=0}^m uᵃ v^{m−a}. The coefficient of x^{j−1}
in the final summand is hⱼ+τ y h_{j−1}. Both this summand
and the multiplying series therefore have nonnegative integer
coefficients as polynomials in u,v,τ, writing hₘ explicitly
and using uv=τ.

For k≤p−1 the old columns used by the recurrence have index
at most p−1. The index p−1 column there is zero, and all
earlier columns have the same positivity by induction. At
p=1 the sole needed column is F₁(j,0)=hⱼ. Thus each relevant
entry is a sum of monomials with nonnegative coefficients
in the paired parameters and τ. Consequently

    |Fₚ(j,k)| ≤ Fₚ(j,k) evaluated with every parameter one.

Each monomial has degree j+k when τ has weight two.

## Evaluation at one

For Q=(1−z)^{2p} take a polynomial of degree at most p in
K=z/(1−z)² with zero constant. It has the required reciprocal
numerator, since zᵈ(1−z)^{2p−2d} does. Its first p coefficients
are arbitrary by triangularity. The coefficient at n≥1 of Kᵈ is

    binom(n+d−1,2d−1)=n ∏_{a=1}^{d−1}(n²−a²)/(2d−1)!.

This identity includes n<d, giving zero. Hence bₙ/n is a
polynomial in n² of degree at most p−1. Lagrange interpolation
at 1²,…,p² gives the multiplier of b_l at n>p as

    (n/l) ∏_{1≤a≤p, a≠l} (n²−a²)/(l²−a²)
      = (−1)^{p−l} · 2l(n+p)! /
        [(p+l)!(p−l)!(n−p−1)!(n²−l²)].

Since the initial coefficients were arbitrary, the evaluation
of Fₚ(j,k) at one is exactly the Goodman multiplier at l=p−k
and n=p+j. The triangle inequality now proves all rows.

## Rigidity

For any j≥1, k<p, if a kernel entry attains its bound, every
positive monomial in its construction has modulus one and all
have identical phase. For k=0, Fₚ(j,0)=Aⱼ contains all monomials
of degree j in the 2p variables, forcing them to be one common
unit α by comparing pure powers and powers with one factor
changed.

Suppose k≥1. The recurrence includes σ F_{p−1}(j,k−1) with
strictly positive evaluation at one. Thus both members of the
last pair must be equal units, and the smaller entry must
attain its bound. For p≥3 induction and arbitrary reordering
of the pairs force all variables equal, because every subset
of p−1 pairs then has this property. For p=2 and k=1 write
the two equal-within-pair units as a and b. At j=1 compare the
monomials in (2b)(2a) and τ=b², forcing a=b. For j≥2 the
recurrence includes both

    (2b) hⱼ(a,a),    (2b) h₁(b,b) h_{j−1}(a,a).

Alignment again gives a=b. This proves rigidity of the entries.

If a row of f is an equality, some b₁,…,bₚ is nonzero by
nonconstancy and valence. At least one entry therefore attains
its bound. Now Q=(1−αz)^{2p} and τ=α². The reciprocal numerator
space has dimension p+1, with basis zᵈ(1−αz)^{2p−2d}, 0≤d≤p,
by triangularity. Hence f is a polynomial in Kα. Homogeneity
gives Fₚ(j,k)=α^{j+k} times the positive Goodman multiplier.
Equality in the final triangle inequality is exactly the phase
condition stated above, independent of j.

## Why moving the level cannot always give a small derivative

Fix 1/2≤r≤1 and a polynomial V of degree p. The functions
f=V(Kᵣ) are included by τ=r² and Kᵣ=J/(1−2rJ). Suppose any
value w has p preimages aᵢ in the disk counting multiplicity.
Each factor Kᵣ(z)−Kᵣ(aᵢ) is a nonzero constant times
(z−aᵢ)(1−r²aᵢz)/(1−rz)². Since Kᵣ is injective this exhausts
all p factors of V−w. Therefore in the polynomial normalization
f−w=c P exp(pT) of free_level.md,

    n Tₙ = 2rⁿ − r^{2n} Σ aᵢⁿ/p.

In particular |T₁|≥2r−r²≥.75 and 2|T₂|≥2r²−r⁴≥7/16.
No such level can meet the derivative requirement of free_level.md
or the second logarithmic bound of euler_kernel.md. For Kᵣᵖ the
level zero has all p preimages at zero. Thus this obstruction
persists even with a perfectly concentrated root cluster.

Run python3 -B research-campaign/goldman/reciprocal.py. It checks
the direct identity against the positive recurrence for 18,720
entries and 2,880 zero boundaries, including positive, negative
and zero pair products. The theorem is an informal proof.
