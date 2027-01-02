# An analytic numerator tail criterion from hook covariance

OpenAI Codex. Informal theorem with an exact polynomial certificate.

Let f be analytic in the disk, f(0)=0, with coefficients Cⱼ. Fix
p≥1. Choose any d=2p numbers |xᵢ|≤1 and write V=∏(1−xᵢz),
uⱼ=[z^j](Vf). For k<p put

    w₁ = 1/p,     wₖ = (k+1)/(p+1) for 2≤k<p.

**All Goodman inequalities hold** if

    |u_p| + 2p/(p+1) Σ_{j≥1}|u_{p+j}|
       ≤ |C_p| + Σ_{k=1}^{p−1} wₖ binom(2p,p−k) |C_k|.

They hold strictly if some C_k with 1≤k<p is nonzero. This
allows analytic numerators of infinite degree and imposes no valence
condition. For instance take p≥2 and U equal to the truncation of
zV at degree p−1 plus ε z^{p+1} exp(z). Then U/V has C₁=1,
u_p=0 and passes whenever 2p e |ε|/(p+1) ≤ binom(2p,p−1)/p.

## Reserving the numerator allowance

Retain m,s,T,F,μ_s,λ from [hook_covariance.md](hook_covariance.md),
with n=p+m, m≥1, k=p−s and L=binom(d+m−1,m). In particular
T=L binom(d,s), F=m(d+m)/(d(m+s)) and λ=m(p+1)/(d(m+p−1)).
Multiplying Vf by 1/V gives the exact transfer

    C_{p+m} = Σ_{s=0}^{p−1} (−1)^s C_{p−s} (H_{m,s}−λ e_s h_m)
          + λ h_m u_p + Σ_{j=1}^m h_{m−j} u_{p+j}.

Here the tail satisfies |h_{m−j}|/L≤m/(d+m−1)<λ d/(p+1) for
1≤j≤m. For s=0 the corrected hook has norm at most (1−λ)L
and the Goodman weight is L. Thus this column saves λ L |C_p|.
For every k<p we will save at least λ T wₖ in the corresponding
column, sufficient for the claim.

## Keeping the loss of the product

Write R=|e_s h_m|/T and D for the Goodman weight of column k.
We have 0≤R≤1, D/(TF)=2k/(d+m−s), and (μ_s−λ)/F equals
r=(k−1)/(m+p−1). Hence

    |H_{m,s}−λ e_s h_m|/(TF) ≤ rR + |H_{m,s}−μ_s e_s h_m|/(TF).

For q,ℓ as follows, the centered term on the right is at most
both q and q ℓ(1−R)/(ℓ−1).

* When m<s put q=(d−s)/(p(d+1)) and ℓ=2. The random disjoint
  pairs in hook_covariance.md bound this term by q E[A]. Besides
  A≤1, we have A≤2(1−B), by induction from (A,B)=(0,1).
  Indeed tA+(1−t²)B≤2(1−tB) follows from
  (1−t²)B≤2(1−t). Choosing a random endpoint in every pair
  gives the uniform s-subset, so R≤|e_s|/binom(d,s)≤E[B].
* When m≥s put q=s(d−s)/(p(d−1)(m+1)) and ℓ=m+1. The simplex
  argument there uses the factor u^{m−1}(1−u²), u=|X|. In
  addition to 2/(m+1) this is bounded by 2(1−u^m)/m, by
  summing a geometric series. The same multinomial identity
  gives R≤|h_m|/L=|E[X^m]|≤E[u^m].

Thus the entire right side is at most max(r,q+r/ℓ), by linearity
on either side of R=1/ℓ. For k=1 we may alternatively take
s(d−s)/(d(d−1)m), since r=0 and AM-GM on 1,u²,…,u^{2m−2}
gives m u^{m−1}(1−u²)≤1−u^{2m}.

## Checking the scalar bounds

At cost r the saving divided by λT is

    1 − s(m+p−1)/((p+1)(d+m−s)) > (k+1)/(p+1).

The right side is the limiting saving at all xᵢ=1 as m tends to
infinity. Thus for k≥2 the allowance is optimal for this fixed
column correction. This does not establish optimality of the
criterion among all possible arguments.

At cost q+r/ℓ write q=N/t as above. The strict comparison with
wₖ is equivalent after positive denominator clearing to

    (d+m)(2k(m+p−1)ℓt−(k−1)t(d+m−s)−N(m+p−1)ℓ(d+m−s))
       − wₖ(p+1)(m+s)(d+m−s)ℓt > 0.

For k≥2 substitute k=2+Z. For m<s put m=1+X, s=m+1+Y.
For m≥s put s=1+X, m=s+Y. The script expands these polynomials
with positive constant and nonnegative coefficients. For k=1
multiply by p and use the same substitution when m<s. When m≥s
and s≥3 use s=3+X, m=s+Y. For s=1,2 and m≥2 put m=2+X and
use the alternative AM-GM estimate. All X,Y,Z are nonnegative.

For k=s=m=1 we have d=4, λ=3/8, D=5 and

    H_{1,1}−λ e₁ h₁ = −(1/2) Σ (xᵢ−e₁/4)².

Its modulus is at most (4−|e₁|²/4)/2≤2, giving precisely the
required saving 3. Equality needs e₁=0, so the u_p term then
vanishes. With C₁ nonzero the right side of the assumed criterion
is positive, and the actual tail uses strictly less than the
available allowance. This proves strictness also in that case.

Run python3 -B hook_tail.py. There are six polynomial comparisons
for wₖ=k/p (270 positive coefficients) and two stronger ones for
k≥2 (151 positive coefficients), plus 3500 rational checks against
the original weights. The general argument remains informal.
