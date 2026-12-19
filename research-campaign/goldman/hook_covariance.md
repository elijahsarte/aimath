# All rows for rational functions with numerator degree below p

OpenAI Codex. Informal proof and exact finite replay. This removes the
order hypothesis of [missing_hook.md](missing_hook.md).

Let p≥1. Suppose f=U/V is analytic on the unit disk, f(0)=0, with
polynomial degrees at most p−1 and 2p respectively. Then **all
Goodman inequalities hold**, strictly for nonzero f. There is no
valence hypothesis here. General analytic p-valent functions remain
outside the argument. For p=1 the only function in this class is zero.

## A centered hook

Cancel common factors, normalize V(0)=1 and write V=∏(1−xᵢz), with
|xᵢ|≤1 and zeros padding the alphabet x to d=2p. Let e and h be
elementary and complete homogeneous polynomials. As in the
[pole transfer](rational_pole_transfer.md), for m≥1 we have

    C_{p+m} = Σ_{s=0}^{p−1} (−1)^s C_{p−s} H_{m,s}(x),
          0 = Σ_{s=0}^{p−1} (−1)^s C_{p−s} e_s(x).

Here the second line is the missing numerator coefficient. Define

    T = binom(d,s) binom(d+m−1,m),    F = m(d+m)/(d(m+s)),
    μ_s = m(d−s)/(d(m+s)),          λ = μ_{p−1}.

Subtract λ h_m times the second equation from the first.
The Goodman weight divided by T is F(d−2s)/(d+m−s), and
μ_s−λ=F(p−1−s)/(m+p−1). Since |e_s h_m|≤T, it suffices to show

    |H_{m,s}−μ_s e_s h_m|/(TF) < c,
    c = 2(p−s)/(d+m−s) − (p−1−s)/(m+p−1)
      = 2/(d+m−s) + (p−1−s)(m+s−2)/((d+m−s)(m+p−1)).

For s=0 the centered hook vanishes and c=m(p+1)/((d+m)(m+p−1))>0. From now
on take 1≤s≤p−1.

Set Aᵢ=xᵢ h_{m−1}(x,xᵢ) and Bᵢ=e_s(x without i). Then

    Σ Aᵢ = m h_m,    Σ Bᵢ = (d−s)e_s,    Σ AᵢBᵢ = (m+s) H_{m,s}.

For the last identity apply the total degree operator z∂z+y∂y to
(h(z)e(y)−1)/(z+y) and add back the same quotient. The resulting
generating function is h(z)e(y) Σ xᵢ/((1−zxᵢ)(1+yxᵢ)).
Take the coefficient of z^{m−1} y^s. Expanding the centered sum by
pairs and taking differences in both alphabets gives

    d(m+s)(H_{m,s}−μ_s e_s h_m)
      = Σ_{i<j}(Aᵢ−Aⱼ)(Bᵢ−Bⱼ)
      = −Σ_{i<j}(xᵢ−xⱼ)² h_{m−1}(x,xᵢ,xⱼ) e_{s−1}(x without i,j).

In particular with
Eᵢⱼ=e_{s−1}(x without i,j)/binom(d−2,s−1), the absolute value
divided as in the desired bound is at most

    s(d−s)/(d(d−1)) Σ_{i<j} |xᵢ−xⱼ|² |Eᵢⱼ|
      · |h_{m−1}(x,xᵢ,xⱼ)| / (m(d+m) binom(d+m−1,m)).       (1)

## Random disjoint pairs for the small rows

The h ratio on the right of (1) is at most 1/(d(d+1)) by counting
at ones. Take s disjoint unordered pairs uniformly, in random order.
Condition on the first pair {i,j}. From each remaining pair choose
one endpoint by independent fair coins. The chosen (s−1)-subset is
uniform by symmetry. Thus |Eᵢⱼ| is at most the conditional expectation
of the product of tₗ=|(xₐ+xᵦ)/2| over the other pairs {a,b}.
The first squared difference is at most 4(1−t₁²).
By exchangeability the sum Σ |xᵢ−xⱼ|² |Eᵢⱼ| is at most
4 binom(d,2)/s times the expected value of

    A = Σₗ (1−tₗ²) ∏_{j≠l} tⱼ.

This sum is at most one. Indeed adjoining t updates (A,B), with
B=∏ tⱼ, to (tA+(1−t²)B,tB). The squared norm decreases by
(1−t²)(A−tB)², starting from (0,1). So (1) is at most

    a = 2(d−s)/(d(d+1)).

## Simplex averaging for the large rows

Let w be uniform on the unit simplex of d nonnegative weights
summing to one and X=Σ wᵢxᵢ. The h ratio in (1) equals
|E[wᵢ wⱼ X^{m−1}]|. This follows by multinomial expansion and the
simplex integral E[∏ wᵢ^{rᵢ}]=(d−1)!∏rᵢ!/(d−1+Σrᵢ)!,
obtained by repeated beta integration. Hence |Eᵢⱼ|≤1 and

    Σ_{i<j} wᵢ wⱼ |xᵢ−xⱼ|² = Σ wᵢ|xᵢ|² − |X|² ≤ 1−|X|²

bound (1) by

    b = 2s(d−s)/(d(d−1)(m+1)).

Indeed u^{m−1}(1−u²)≤2/(m+1) for 0≤u≤1, by maximizing at
u²=(m−1)/(m+1), including m=1.

## Paying for the common multiplier

For m≥p we have s(d−s)≤p²≤d(d−1)/3 and d+m−s<3(m+1),
so b<2/(d+m−s)≤c. For 1≤m≤p the difference c−a multiplied
by (d+m−s)(m+p−1) is concave quadratic in m, so check the ends.
At m=1 we have c≥1/p>a, since its numerator over the common
denominator is (p−s)(s−1)+d+1−s. At m=p the difference c−a
is concave in s, since 2(p−s)/(3p−s)=2−4p/(3p−s).
At s=p−1 we have c=2/(2p+1)>a. At s=1 the required inequality
reduces to

    p²(p+1)(2p+1)−(2p−1)²(3p−1)
      = 2v⁴+7v³+11v²+17v+15 > 0,   v=p−2.

This proves the strict transfer for every s. The first p coefficients
cannot all vanish unless U=0.

Run python3 -B hook_covariance.py for the exact finite replay of the
identities and estimates. The general argument is informal. No Lean
certification is claimed.
