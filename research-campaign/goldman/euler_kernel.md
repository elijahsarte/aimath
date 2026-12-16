# A logarithmic coefficient criterion without any root-radius hypothesis

**Informal theorem with exact scalar checks.** Let p≥2. Suppose

    f(z)−f(0)=P(z) exp(pT(z)),

where P is a nonzero polynomial of degree at most p with P(0)=0
and T is analytic on the disk. If

    |T₁|≤1.30,       n|Tₙ|≤.06    (n≥2),

then all Goodman inequalities are strict. No valence assumption
is needed for this sufficient condition. Zeros of P may lie
anywhere, and T may be constant. This criterion trades the small
first derivative of the earlier arguments for control of the
higher logarithmic coefficients.

## A recurrence for every kernel entry

Absorb the constant of T into P. Write A=exp(pT), B=1/A,
and H(j,k)=Σ_{i=0}^k Bᵢ A_{j+k−i}, as in kernel.md. Formal
series division gives the identity

    G(x,y)=(A(x)B(y)−1)/(x−y)=Σ_{j≥1,k≥0} H(j,k) x^{j−1} yᵏ.

Indeed (x−y)G telescopes and the edge x=0 follows by AB=1.
Write λₙ=npTₙ. Apply x∂ₓ+y∂ᵧ to the numerator to get

    (1+x∂ₓ+y∂ᵧ)G = Σ λₙ (xⁿ−yⁿ)/(x−y)
                        + Σ λₙ (xⁿ−yⁿ)G.

With m=j+k this says

    m H(j,k)=λₘ+Σ_{n=1}^{j−1} λₙ H(j−n,k)−Σ_{n=1}^k λₙ H(j,k−n).

In particular put β=1.30, γ=.06 and let Rₘ be the coefficients of

    W(z)=exp[pβz+pγ Σ_{n≥2} zⁿ/n].

Then |H(j,k)|≤binom(m−1,k) Rₘ. To see this use the recurrence
inductively. For each n<m the sum of the two applicable binomial
factors is at most binom(m−1,k). For n=1 this is Pascal's identity.
Increasing n only decreases each factor, using its complementary
index j−1 in the second sum. Missing terms count as zero.
The constant term λₘ costs at most the same binomial factor times
its absolute bound. The resulting recurrence is exactly mRₘ
from the logarithmic derivative of W.

The Goodman multiplier for b_{p−k} at p+j divided by binom(m−1,k)
is

    binom(2p+j−1,m) [1−km/((2p−k)(2p+j−k))].

For fixed m this decreases with k while j=m−k. It suffices to
bound Rₘ strictly below this expression for k=min(m−1,p−1).
Then substitute the kernel identity for the coefficients of f
as in kernel.md. There is a nonzero coefficient among the first p
because P is nonzero, vanishes at zero and has degree at most p.

## First range, 1≤m≤p

Set C=1.357. Expanding the two factors of W separately and bounding
m!/(m−i)! by mⁱ shows

    Rₘ ≤ (βp)ᵐ/m! · exp[pγ Σ_{n≥2} (m/(βp))ⁿ/n]
       ≤ (Cp)ᵐ/m!.

Indeed (m/p)ⁿ≤m/p, and β exp(γ Σ β^{-n}/n)<C with sum starting
at two. The script checks this using 100 terms and a geometric
tail followed by an upper Taylor bound on the exponential.

At k=m−1 we need to compare (Cp)ᵐ/m! with

    binom(2p,m) [1−m(m−1)/((2p−m+1)(2p−m+2))].

The ratio is log convex in integer m. The factor
(Cp)ᵐ (2p−m)!/(2p)! has increasing successive ratios. The bracket
is positive and concave on [1,p] since the subtracted function
is a product of nonnegative increasing convex functions there.
Its reciprocal is therefore log convex. It suffices to check
m=1 and m=p.

At one use C<2. At p the bracket is 2(2p+1)/[(p+1)(p+2)].
The script checks 2≤p<40 exactly. For p≥40 this bracket exceeds
2/p and (2p)!/p!≥(4p/e)ᵖ by integrating log from p to 2p.
The inequality p(Ce/4)ᵖ<2 holds at 40 and decreases thereafter.

## Tail, m>p

At k=p−1 the target is

    Uₘ=binom(p+m,m) · 2(p+m+1)/[(p+1)(m+2)].

Its successive ratio satisfies mUₘ/U_{m−1}=m+p−(p−1)/(m+2).
On the other hand the differential equation for W gives

    m Rₘ=(m−1+βp)R_{m−1}−(β−γ)pR_{m−2}.

The coefficients are positive. Using the same formula one
step earlier gives R_{m−2}/R_{m−1}≥(m−1)/(m−2+βp)≥1/(1+β).
Since β−1<(β−γ)/(1+β), we obtain
mRₘ/R_{m−1}<m+p−1<mUₘ/U_{m−1}. Induction finishes.

Run python3 -B research-campaign/goldman/euler_kernel.py.
The script checks the analytic constants and also computes 3,276
individual scalar comparisons from the positive recurrence for
2≤p≤40 and 1≤m≤4p. The theorem is not Lean-certified.
The hypotheses on T are additional assumptions, and the proof
does not infer them from p-valence.
