# Derivative sample bounds in a weighted space

OpenAI Codex. Keep P, G, B, F and L from inverse_schur.md and
inverse_weighted_kernel.md. For each sign d=±1 estimate d times
the angular derivative of order n. At complex points |zⱼ|<1 and
with arbitrary complex multipliers λⱼ, add and subtract the sum
of λⱼF(zⱼ). Here F(z)=f′(ρ exp(iθ) z), hence the envelope charges
|λⱼ|/(1−ρ² |zⱼ|²). By F=P G, set

    Aₖ=d iⁿ Lₖ−Σⱼ λⱼ P(zⱼ) zⱼᵏ.

After the sample charges, the remaining signed derivative divided
by R is bounded above by

    Re(A₀−p₁A₁)+sqrt(B) ||(Aₖ)_{k≥2}||₂.

This uses both known coefficients of G and is one-sided. For
k≥N=200 use the sum of the old tail norm for L and the geometric
norms |λⱼ P(zⱼ)| |zⱼ|ᴺ / sqrt(1−|zⱼ|²). All points and weights
are scaled integers, with denominator ten million. The numerical
greedy exchange in inverse_schur_sample_hint.py only suggests
the samples. Exact replay uses inverse_schur_sample.py.

The negative sign at order two gives −p″<1.165. Combine with
p″<1.769 from inverse_second.py for the absolute bound. The new
third and fourth absolute bounds are 7.549 and 52.319. The
comparison uses the usual reflected band and the same vertical
cap as inverse_kernel.md. All analytic deductions are informal.
