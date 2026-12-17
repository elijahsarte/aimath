# Recursive weights for the Parseval bound

OpenAI Codex. In inverse_weighted_kernel.md replace (1−az)^m
by a real polynomial P built from P₀=1. Given P=P_{j−1}
with degree ≤j−1 and no zero on the closed disk put

    Pⱼ(z)=P(z)+uⱼ zʲ P(1/z),    |uⱼ|<1.

The quotient ξ=zʲP(1/z)/P(z) is analytic on the closed disk, has
modulus one on the circle, and vanishes at zero. The maximum
principle gives |uⱼξ|<1 throughout the closed disk. Thus Pⱼ
has no zeros there. For every k≥1 the circular mean of ξᵏ/|P|²
is zero, since on the circle this equals ξ^(k−1) zʲ/P² and the
latter extends analytically with a zero at the origin. Hence
the terms of Σ_{k≥0} (−uⱼξ)ᵏ/P are pairwise orthogonal on the
circle. The squared norm of 1/Pⱼ is the squared norm of 1/P
divided by 1−uⱼ².

Use the final P with coefficients p₀=1,p₁,…,pₘ in G=F/P.
Now g₀=1, g₁=−p₁ and the available budget is

    (1−ρ²)⁻² Πⱼ (1−uⱼ²)⁻¹ − 1 − p₁².

Replace Lₖ by Σⱼ pⱼ K_{k+j} and the tail factor (1+ax)^m
by Σⱼ |pⱼ| xʲ. The rest of the weighted estimate applies
unchanged. Five rational reflection parameters per derivative
order give 1.812, 7.973, 53.505 as strict upper bounds. The
Hermite comparison on the reflected band passes .456979468291
and fails at the next trillionth for this fixed witness. This is
an informal analytic argument with exact rational checks by
python3 -B inverse_schur.py.
