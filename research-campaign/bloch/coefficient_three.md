# A direct coefficient certificate for the normalized derivative

OpenAI Codex. Suppose g=f′ is holomorphic in the open unit disk, g(0)=1
and |g(z)|≤1/(1−|z|²). Write g(z)=1+Σ a_k z^k. Rotate the source so
a₃ is nonnegative real. Average g over the three cube roots of unity,
then average with the reflected function z↦conjugate(g(conjugate(z))).
The resulting function is h(z³) where

    h(w)=1+Σ_{j≥1} β_j w^j,    β_j=Re a_{3j},    β₁=|a₃|.

For |w|≤r³ we have |h(w)|≤1/(1−r²) by convexity, evaluating at any
cube root of w. Cauchy's estimate at radius √(k/(k+2)) gives
|a_k|≤(k+2)(1+2/k)^(k/2)/2≤34(k+2)/25, since exp(1)<2.72.
For example the series through 1/5! followed by 7/(6·6!) bounds exp(1).

Each rational sample contains a radius r, a point w of modulus at most
r³, a normal η of modulus at most one and a nonnegative weight λ.
Thus Re(η h(w))≤1/(1−r²). Sum these inequalities after multiplication
by λ. Put c_j=Σ λ Re(η w^j). At cutoff N=90 the tail per sample before
weighting is bounded by

    T(r)=(34/25) v^(N+1) [(3N+5)/(1−v)+3v/(1−v)²],   v=r³.

The verified inequality is

    c₁ |a₃| ≤ Σ λ[1/(1−r²)−Re η+T(r)]
                  + (34/25) Σ_{j=2}^N (3j+2)|c_j|.

No assumptions on the other coefficients beyond Cauchy's estimate are
needed. All unknown β_j are real after averaging. The exact replay tests
c₁>0, so division is legitimate. This yields an independent sufficient
coefficient bound for the radius and shifted checks.

coefficient_three_hint.cpp exchanges candidate supporting linear
inequalities in a floating-point search truncated at 48 terms. Its output
is used only for proposals. In the stored JSON row [k,x,y,a,b,m], the
radius is k/100 and the entries w=(x+iy)/D, η=(a+ib)/D, λ=m/D use
D=10¹⁴. The verifier reconstructs all c_j with integer products and
checks the resulting upper comparison by rational arithmetic.

Run python3 -B -X utf8 coefficient_three.py. The 32 stored supports
give |a₃|≤3.288068115464, improving on 3.2888. To generate another
proposal append --generate with an unused JSON path. Floating-point
proposals can vary by platform. The stored rational check does not
compile or use the C++ program.
