# A missing numerator coefficient and arbitrary pole phases

OpenAI Codex. Informal theorem with exact finite checks. Fix p≥1.
Let f=U/V be analytic in the unit disk, with polynomial degrees
at most p−1 and 2p respectively. Suppose the order at zero is
at least ⌈p/3⌉. Then **every Goodman inequality holds**, with
no valence hypothesis. This does not cover the unrestricted
analytic problem.

Cancel common factors, normalize V(0)=1, and pad the list of
reciprocal poles x with zeros to length d=2p. Thus |xⱼ|≤1.
For n=p+m, m≥1, use the notation of rational_pole_transfer.md.
Write s=p−k and r for an upper bound on the occurring s, so
0≤s≤r≤2p/3. The missing coefficient gives

    0 = [z^p]U = Σ (−1)^s e_s(x) C_{p−s}.

Multiply this equality by λ h_m(x), with λ=m/(m+r), and
subtract from the hook transfer. It suffices to bound the sum
of absolute monomial coefficients of

    H_{m,s} − λ e_s h_m

by D(p,p−s,p+m) for every occurring s.

## The coefficientwise gain

In a monomial of degree m+s with b distinct variables, e_s h_m
has coefficient binom(b,s) by choosing the s column entries.
The hook has coefficient binom(b−1,s), since the least variable
must be in the row and cannot occur in the column. For positive
first coefficient the ratio y=1−s/b lies in [0,L], L=m/(m+s).
In particular λ≤L. With weights given by e_s h_m at all ones
and normalized to total one, the mean of y is

    μ = L(d−s)/d,

by the hook count of rational_denominator_range.md. Since
min(y,λ)≥λ y/L, the normalized absolute coefficient sum satisfies

    E|y−λ| = μ+λ−2 E min(y,λ) ≤ μ−λ(d−2s)/d.

The normalized target is μ−ms/(d(d+m−s)), using the weight
ratio in rational_pole_radius.md. Hence it suffices that

    (d−2s)(d+m−s) ≥ s(m+r).

Indeed d−2s≥s and d−s≥r. This argument applies simultaneously
to all initial coefficients with the same multiplier, including
s=0. The final inequality is strict for all s, since d−s>r
and d>0. Nonzero f thus has strict Goodman inequalities.

Run python3 -B missing_hook.py to check the two coefficient
counts by explicit row and column enumeration and the normalized
transfer and Goodman weights by exact arithmetic. No Lean claim.
