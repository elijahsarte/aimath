# Explicit finite obstruction to a common descending pair

**Informal theorem with exact scalar certificate.** There is a
bivalent f for which no |u|,|v|≤1 simultaneously satisfy even
the first 159,999 nontrivial coefficient inequalities

    |[zⁿ]g|≤n,    2≤n≤160000,    g=(1−uz)(1−vz)f/z.

The number is an upper bound on the needed cutoff, with no
minimality assertion. This concerns descent, not the bivalent
Goodman inequalities for f itself.

Use the slit maps of descent_obstruction.md. This time choose each
pair of angles by A=cot(θ/2), B=cot(η/2), with (A,B)=(9,2)
and (5,1) respectively. Then t=(1+B²)/(1+A²) and
exp(iθ)=(A+i)/(A−i). Put Ψ=ψ₂∘ψ₁, φ=K∘Ψ/Ψ'(0), f=φ².
Thus φ is normalized univalent and f is bivalent. Write
t=|Ψ'(0)|=t₁t₂ and a=[z²]φ. In the script exact rational
complex arithmetic gives |a−1|>1+δ for δ=.0065.

Suppose the inequality at n=2 holds. Then |2a−u−v|≤2, so
at least one of |1−u|,|1−v| exceeds δ. For real 0<r<1,
|1−ur|≥r|1−u| and |1−vr|≥1−r, with roles exchangeable.
Thus |g(r)|≥δ(1−r)|φ(r)|².

Each ψ fixes 1 with derivative A/B there. Indeed
|K'(exp(iθ))|=cot(θ/2)/(4 sin²(θ/2)), so the derivative
modulus follows by the chain rule and the formula for t.
The derivative is positive real by differentiating the boundary
arc map and its increasing angle. Hence Ψ'(1)=L=45/2.
Schwarz–Pick on r and a real point tending to 1 gives

    |1−Ψ(r)|²/(1−|Ψ(r)|²) ≤ L(1−r)/(1+r).

This follows by using the equivalent quotient with numerator
|1−conj(Ψ(s))Ψ(r)|² and dividing by 1−|Ψ(s)|², then multiplying
both sides by 1−s² and passing to the limit. Accordingly
|1−Ψ(r)|≤x=2L(1−r)/(1+r), using 1−|Ψ(r)|²≤2|1−Ψ(r)|.
At r=1999/2000, x<1 and therefore

    |g(r)| ≥ δ(1−r)(1−x)²/(x⁴ t²) > 8,000,000.

On |z|=R=3999/4000, Schwarz's lemma gives |Ψ(z)|≤R.
Thus max |g|≤4R/[t²(1−R)⁴]. Cauchy now bounds the sum
past N=160000 by this maximum times (r/R)^{N+1}/(1−r/R).
The numerator power is below exp(−40). If all coefficients
through N satisfy the desired inequalities, the result is

    |g(r)| ≤ r/(1−r)² + 4R exp(−40)/[t²(1−R)⁴(1−r/R)]
           < 5,000,000,

a contradiction. Run python3 -B research-campaign/goldman/finite_descent.py.
All scalar comparisons are rational, using a 12-term lower Taylor
sum for e. This argument has no Lean verification.
