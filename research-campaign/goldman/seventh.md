# Bivalent degree-seven polynomials from the fifth row

**Informal argument.** Let P be a degree-seven polynomial taking each
value at most twice in the open unit disk. Normalize P(0)=0 and write
aⱼ for its coefficients. Then all Goodman rows from the fifth onwards
hold at valence two. The proof uses the multiplicity observation in
sextic.md.

For a double zero at the origin, factor out z². All five remaining
roots are exterior, so |aₙ|≤binom(5,n−2)|a₂|. If the origin is the
only zero inside and is simple, factor out z to obtain
|aₙ|≤binom(6,n−1)|a₁|. Both estimates suffice for 5≤n≤7.

Otherwise let P=z(z−u)Q with 0<|u|<1 and Q an exterior quintic.
Normalize Q(0)=1 by scalar division. The reciprocal factors of Q
have modulus at most one. Thus 5|a₁|+|a₂|≥1 and
|aₙ|≤binom(5,n−2)+binom(5,n−1) for n=6,7. This is enough because
the two rows have weights (64,35) and (105,56) respectively.
Higher coefficients vanish.

## The fifth row

Suppose |a₅|>35|a₁|+20|a₂| with a₁≠0. The cubic
a₁+a₃t+a₅t²+a₇t³ has three nonzero roots. If all have modulus at
least 3/10, the second elementary symmetric function of their
reciprocals has modulus at most 3(10/3)²<35. This function equals
a₅/a₁, a contradiction. Pick a root t with T=|t|<3/10.

The two square roots of t have the same image w, so P−w factors
as (z²−t)R with R exterior. Normalize again by R(0), and write
S,E,F,G,J for the elementary symmetric functions of the five
reciprocals with signs chosen so R=∏(1+xᵢz), |xᵢ|≤1. Now

    a₁=−tS,    a₂=1−tE,    a₅=F−tJ.

Put s=|S|≤5. We have |J|≤1, |F|≤10 and

    |E|≤5/2+3s²/10=B(s),     |F|≤(s³+15s+10)/6.

Indeed E=2S²/5−Σ(xᵢ−S/5)²/2 with centered energy at most
5−s²/5. The second estimate follows from Newton’s identity as in
sextic.md.

For 0≤s≤1 the desired right side minus |a₅| is at least

    35Ts + 20(1−TB(s)) − 26/6 − T.

This is affine in T and concave in s, so the four corners suffice.
The minimum is 11/30. For 1≤s≤5, concavity and the two endpoint
values give 35s≥11B(s). The right side is therefore at least
11(T|E|+|1−tE|)≥11, while |a₅|≤10+T<11. Both cases contradict
the violation.

The script seventh.py checks the endpoint inequalities and factorial
weights exactly. There is no new Lean verification. The third and
fourth rows remain to be addressed for this degree.
