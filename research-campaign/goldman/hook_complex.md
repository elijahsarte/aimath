# Complex perturbations controlled by a uniform derivative bound

OpenAI Codex. Informal extension of [hook_valent.md](hook_valent.md).
Keep p≥10, p/3≤k≤2p/3, s=p−k and 0<ε≤1/8. Put

    g(z) = z/(1−z)² + ε z + D(z),

where D is analytic on the disk, D(0)=D′(0)=0 and |D′|≤ε/8
throughout. The arguments of its coefficients are unrestricted.
Write L for the sum of absolute coefficients of (1−z)²g.
For every complex a satisfying

    (9L/40)^s ≤ |a| < (1/4+15ε/16)^s,

the function g^p+a g^k is exactly p-valent and satisfies all
Goodman inequalities strictly. One may replace L by the explicit
upper bound 1+9ε/2, still leaving a nonempty annulus. The use
of the actual L retains the earlier family.

## Perturbation estimates

Write D=Σ δⱼ zʲ starting at j=2. The divided difference of D has
modulus at most ε/8 by integrating on the segment, and Schwarz's
lemma gives |D′(z)|≤ε|z|/8, hence |D(z)|≤ε|z|²/16. The univalence,
disk inclusion and valence arguments of hook_valent.md apply
unchanged. By Parseval on interior circles and monotone convergence,

    Σ j² |δⱼ|² ≤ (ε/8)².

Since Σ_{j≥2} 1/j² ≤ Σ_{j≥2} 1/(j(j−1)) = 1, the absolute
coefficient sum of D is at most ε/8. Thus L≤1+9ε/2≤25/16.

## Recovering the positive comparison

Put G=g−D. For i=k,…,p−1 write bᵢ=(i+1) binom(2p,p−i).
The adjacent ratio satisfies

    b_{i+1}/bᵢ = (i+2)(p−i)/((i+1)(p+i+1)) ≤ 3/5 = r,

because i≥k≥4 and i≥p/3. For H vanishing to order at least k
define N(H)=Σ_{i=k}^{p−1} bᵢ |[zⁱ]H|. For a series W let
M(W)=Σ |[zⁱ]W| rⁱ over all i≥0. By convolution and the ratio
bound, N(WH)≤M(W)N(H).

Since G/z=(1−z)^{-2}+ε, geometric expansion gives

    M(z/G) ≤ (1+r)²/(1−ε(1+r)²) ≤ 64/17.

Cauchy and the derivative estimate give

    M(D/z) ≤ (ε/8) sqrt(Σ_{j≥2} r^{2j−2}/j²)
            ≤ (ε/8) r/(2 sqrt(1−r²)) = (ε/8)(3/8).

Thus M(D/G)≤3/136. In G^k=(1+D/G)^{−k}g^k the multiplier
has M at most (1−3/136)^{−k}. Positivity applies to G, so
with S from hook_valent.md,

    N(g^k) ≥ (1−3/136)^k N(G^k) ≥ (1−3/136)^k S.

Since the columns before p are contributed by a g^k alone,
it suffices to compare this bound with the numerator estimate.
The only change to the degree comparison of hook_valent.md is
to replace 49/32 by L/(1−3/136)≤425/266<8/5. Use 8/5 for
simplicity. Check p=10,…,15 directly and the six endpoint
progressions starting at 16,17,18 by the same positive polynomial
certificate, replacing 32/49 by 5/8. Ratio monotonicity is
unchanged.

Run python3 -B hook_complex.py. Exact computations cover six
polynomials, 27 small cases and 1733 adjacent ratios. The general
analytic argument remains informal.
