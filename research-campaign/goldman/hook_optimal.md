# A sharp analytic numerator criterion for every Goodman row

OpenAI Codex. Informal theorem with exact polynomial checks. Fix
p≥1. Let f(z)=Σ Cₖ zᵏ be analytic in the unit disk with f(0)=0.
Take any d=2p complex numbers |xᵢ|≤1 and put

    V=∏(1−xᵢz),     uⱼ=[zʲ](Vf),     Bₖ=binom(2p,p−k).

All Goodman inequalities hold if

    (p+1)|u_p| + 2p Σ_{j≥1}|u_{p+j}| ≤ Σ_{k=1}^p (k+1) Bₖ |Cₖ|.     (1)

They hold strictly if some Cₖ with k<p is nonzero. For p≥2
every coefficient k+1 and the penalty 2p in (1) are individually
optimal over this analytic class. The criterion imposes no valence
hypothesis. The examples establishing sharpness need not be
p-valent. This does not settle the general Goodman conjecture.

## Sharing the simplex average with the numerator

Keep the notation of [hook_tail.md](hook_tail.md). For n=p+m,
m≥1, let L=binom(d+m−1,m) and λ=m(p+1)/(d(m+p−1)).
For this row define

    τ = max( |h_m|/L, max_{1≤j≤m} (m+p−1)|h_{m−j}|/(mL) ).

This lies in [0,1]. The two terms involving u in the transfer
of hook_tail.md now cost at most

    λ L τ ( |u_p| + d/(p+1) Σ_{j≥1}|u_{p+j}| ).

Thus every column allowance can be multiplied by τ when
proving sufficiency. All columns k≥2 pass even with τ=1 by
hook_tail.md, as does k=p including p=1. It remains to handle
k=1 for p≥2. Here s=p−1, T=B₁ L, F=m(d+m)/(d(m+s)),
μ_s=λ. Write q=|H_{m,s}−λ e_s h_m|/(TF). The strict comparison
for the first column is exactly

    q + 2τ/(d+m) < 2/(p+m+1).                                   (2)

Use the simplex average in [hook_covariance.md](hook_covariance.md)
and put u=|Σ wᵢ xᵢ|, A=(p−1)(p+1)/(d(d−1)). We have

    q ≤ A E[u^{m−1}(1−u²)] ≤ (2A/m) E[1−u^m].

The second inequality follows by summing a geometric progression.
The normalized complete homogeneous polynomials of every degree l
are bounded in modulus by E[u^l] by the same multinomial identity.
In particular |h_m|/L≤E[u^m]. The j-th term in the inner maximum
is bounded by cⱼ E[u^{m−j}] with

    cⱼ = (m+p−1)/m ∏_{i=0}^{j−1} (m−i)/(d+m−1−i).

Write z=m/(d+m−1). We have cⱼ≤(m+p−1)zʲ/m≤1. Since
j zʲ≤z/(1−z), we have cⱼ j/m≤(m+p−1)/(m(d−1))=1−α,
where α>0. The tangent bound for the concave power with
exponent (m−j)/m gives

    cⱼ u^{m−j} ≤ cⱼ (1−(1−j/m)(1−u^m))
               ≤ 1−(1−cⱼ j/m)(1−u^m).

It follows that τ≤1−α E[1−u^m]≤1−α m q/(2A).
This preserves the loss of the same moment in every tail term.

## Scalar verification

The resulting upper bound for the left side of (2) is affine
in q. At q=0 it is strictly below the target. To check the
other endpoint take the disjoint-pair cap C=(p+1)/(p(d+1))
when 2m<p, and the AM-GM cap C=A/m otherwise, as in hook_tail.md.
At q=C inequality (2) follows from

    C [(p+2)d − (3p−1)m](p+m+1) < 2(p−1)(p+1).

After canceling common positive factors and moving the bracket
product to the right, compare that product with 2(p−1)p(d+1)
for the pair cap or 2d(d−1)m for AM-GM. The differences have
nonnegative coefficients and positive constant terms in each
of these cases with X,Y nonnegative.

* For 2m<p take m=2+X, p=2m+1+Y, or m=1, p=5+X.
* For 2m≥p take p=4+2X or p=5+2X and m=⌈p/2⌉+Y.
  For p=2,3 take m=2+X.

The only remaining cases are m=1 and 2≤p≤4. Set t=|Σ xᵢ|/d.
Then τ=max(t,1/2). In the pair sum (1) of hook_covariance.md, use
|Eᵢⱼ|≤1, h₀=1 and Σ_{i<j}|xᵢ−xⱼ|²≤d²(1−t²). This yields

    q ≤ b(1−t²),     b=Ad/(d+1).

For t≤1/2 check min(b,(p+1)/(p(d+1)))+1/(d+1) against
the target. For t≥1/2 complete the square to use the bound
b+1/(b(d+1)²). Both comparisons are strict for each p.

## Individual sharpness

Use aligned poles xᵢ=1. Divide (1) by p+1 and write
aᵢ=(i+1)/(p+1) and β=d/(p+1). Pick any 2≤k≤p and set

    Cₖ=(−1)^{p−k}/Bₖ,     C₁=(−1)^p v/B₁

with all other initial coefficients zero. These prescribe u up to
degree p by multiplying the initial polynomial by V. In particular
u_p=1−v. Put u_{p+1}=t=1/d and every later u equal to zero.
The resulting f=(Σ uⱼ zʲ)/V is analytic in the disk.

For 0<v<1 the criterion reads 1−v+βt≤aₖ+a₁v, with equality at

    v₀=(p−k+dt)/(p+3) ∈ (0,1).

As m increases the signed coefficient C_{p+m}/L tends to
(p+k)/d−v(p+1)/d+t by the hook counts at ones and the limit
of the first tail ratio. The Goodman right side divided by L tends
to k/p+v/p. Their difference is

    (p−k+dt−(p+3)v)/d.

Any increase of aₖ or a₁, or decrease of β, gives strict slack
at v₀. By continuity one may take v slightly smaller, still
satisfying that relaxed criterion. Now the difference is positive,
so some finite row fails. This proves every indicated sharpness
claim, including the column k=p.

Run python3 -B hook_optimal.py. The six symbolic expansions
have 38 positive coefficients. Three short cases, 267 direct
bounds and 3380 tail ratios pass exact checks. The script also
checks 459 explicit failures at m=10^10 when one normalized
constant is relaxed by 1/1000, using rational weight formulas.
The analytic proof and coverage argument remain outside Lean.
