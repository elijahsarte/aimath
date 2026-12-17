# Cauchy kernel estimates for projection derivatives

OpenAI Codex. Informal analysis under the normalized derivative
envelope of inverse_slope.md. This improves all three absolute
bounds for the second through fourth derivatives used in the
horizontal Hermite test. It applies to every projection angle.

Take R=.59, x=R/ρ, y=x², R<ρ<1. For n≥1 the nth derivative of
the radial projection p is the real part of

    iⁿ R Σ_{k≥2} aₖ kⁿ Rᵏ exp(ikθ)/(k+1).

By Fourier integration this equals, before taking real parts,

    iⁿ R ∫ f′(ρ exp(i(θ+s))) Kₙ(x exp(−is)) ds/(2π),

where Kₙ(z)=Σ_{k≥2} kⁿ zᵏ/(k+1). All terms integrate absolutely
since both series converge on larger circles. Thus it suffices to
bound the normalized L¹ norm of Kₙ and multiply by R/(1−ρ²).

Let H(z)=Σ_{k≥2} zᵏ/(k+1), J(z)=Σ_{k≥2} k zᵏ/(k+1). Put
S=1/(1−y) and T=(1+y)/(1−y)³. Parseval bounds the L¹ norms of H
and J by y√S/3 and y√S, respectively. Also S and T are the means
of |1−z|⁻² and |1−z|⁻⁴ by expanding (1−z)⁻¹ and (1−z)⁻².
The mean of |1−z|⁻³ is therefore at most √(ST). Polynomial
division in k and geometric series summation give

    K₂(z)=z²/(1−z)²+H(z),
    K₃(z)=2z²/(1−z)³+J(z),
    K₄(z)=z²(5+z²)/(1−z)⁴+H(z).

In the last line the polynomial term in the coefficient is
k³−k²+k−1=5 binom(k+1,3)+binom(k−1,3). In particular the fourth
bound uses cancellation within the kernel before integration.
The triangle inequality yields the respective upper bounds

    y S + y√S/3,
    2y√(ST) + y√S,
    y(5+y) T + y√S/3.

Multiplying by R/(1−ρ²) at ρ=.82,.86,.89 respectively gives
2.381, 10.697 and 56.002 as strict upper bounds. These are
absolute values. For the one-sided estimate in the vertical
comparison the earlier 1.769 is still better for p″.

With the recentered projection and slope estimates, the interval
calculation from inverse_hermite.md gives K<676.594602 at
(a,d)=(3/40,1/2). The reflected band then passes .456787260179
and fails .456787260180 for this fixed witness on the trillionth
grid. This neither excludes other witnesses nor establishes such
a threshold outside the band. Run python3 -B inverse_kernel.py
to verify the exact rational estimates.
