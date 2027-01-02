# Separate the two signs of phase loss

OpenAI Codex. Informal theorem with exact rational certificates.
For complex polynomial lifts of normalized univalent functions,
the Goodman row at n=p+1+h holds for **p≥60h**, h≥1.
Independently the column j holds whenever p≥180 and
max(p−j,h)≤p/14. Use average_euler.md and absorb_even.md.

## One-sided deficits on transfer paths

In the path expansions of H_m and L_m in lift_euler.md and
log_paths.md, write each signed term as its signed real mass
times an expected phase. The sign for fixed m depends on the
parity of the number of jumps, alternating between parities,
because the reversed transfer contributes a minus per jump
and the driver sign change is common to degree m. Every phase
has real part at most one. Thus the real deficit from Koebe
is the difference of two nonnegative sums, bounded in absolute
value by the **larger**, rather than the sum, of their bounds.

For a composition with jump-square sum q, charge mq in real
and √(2mq) in imaginary units by singleton_paths.md. On the
all-singleton path the ordered integral of the symmetric product
gives μ^m, so use m and zero. Multiply these by the positive
masses of lift_euler.md for H and 2^(number of jumps) for L.
Take the minimum with the old bounds in each component. For
example L₃ improves from (18,108,324) to (18,64,120). The script
uses this through m=8 and keeps the remaining caps.

At μ≥.86 use H₂=4μ²−ν with cap (4,2.7,8). Indeed the imaginary
bound is half that for L₂ in log_paths.md, and the real deficit
is between −.56η and 8η. For μ<.86 the absolute cap 4 still
works by 4μ²+1<4. Replace the degree-two numerator of A−1 by
the same ν estimate in its two monomials.

## High columns

Put M=p−j+h. For M≥13, 9…12, 5…8, 1…4 respectively take x
equal to 1/14, 1/15, 1/18, 1/25. Use average_euler.md with
the reciprocal caps in sign_caps.py, truncating after degree 79
and charging p≥180. The exact normalization there also implies
Z₀≤1+x/2, since

    (1−k/p)(2p+h+1)/(2p+h+1−k) ≤ 1.

Hence the kernel cost becomes

    [max(0,w−1)(2+x/2+b)+v²]/(1−x)².

This costs less than the mean saving times M in every interval.
At μ<.86 increase the envelope slope from 3.4 to 3.5, replacing
1.7 by 1.75 in the last comparison. Both tests pass.

## Direct steps

For h≥3 take p≥60h, hence p≥180. In the signed comparison,
at μ≥.8 use H₂ cap (4,3.1,8) and L₂ cap (5,6.1,8.8), using
the same formulas at η≤.2. At μ<.8 their absolute bounds follow
from |ν|≤1. The nonlinear direct ratio cap at radius 1/60 is
(.061,.092,.228). Its reciprocal test closes at (.7,.125,1)
with real part of the ratio at least 1.539. Directly sum the
component caps for R of linear_rows.md at this improved reciprocal
times 1/60. The normalized step cap becomes (1.35,.084,1.57).
Use direct squared savings 1.53η, giving T≥3η and T≥1.53hηU.
The low-μ envelope is 1.662, hence .831 per step.

## Use the insertion prefactor

In the ranges d≤p/c, c=12,8,5,3,2 and then unrestricted, write
v for the preceding denominator, initially 16. We have s>p/14+1
by the high-column criterion and s>p/v−h. Thus

    a=max(60/14,60/v−1),   S=max(floor(ah)+1,floor(60h/14)+2)
    g=max(1/14,1/v−1/60),  β=1+g/(2+3/180−g)

give s≥S and s≥pg. In the density calculation of linear_rows.md
the exact V ratio gives a factor beyond the usual 2(j+b)/(b+1),

    (2j+2b+1)/(2j+b+1) = 1+b/(2j+b+1) ≥ β

at b=s,…,s+r−1 by j=p+1−s. Divide each old insertion cost L_r
by β^r. In particular the first cost is now b=1/(fβ), where f
is the minimum singleton fraction.

For the coefficient ratio at step i, N=p+1+i, its denominator
after division by N is (s+i+1)(2−(s+i−1)/N). This is increasing
in s for s+i<N and increasing in N. The ratio is therefore at most

    2.017(h−i)/[(S+i+1)(2−(S+i−1)/(60h+1))].

For h≥16 substitute ah for S first to obtain the geometric bound
q=2.017/[a(2−(a+1)/60)].

## Final checks

Use average_rows.py's cut tests with j≥max((c−1)t,181−t) in
the exact recurrence. The new f table is in sign_rows.py, in
hundredths. For c=1 the fraction is .12. In the first loss use
Young with .02δ₁+.177η, taking the bound

    max(1.02b,1+(1.02(b+.25)+1.57+.18)/(1.53h)).

For later losses substitute 1.53,1.6,.036,1.35 in the formula
of absorb_even.md. Use r²·1.35^(2r−2)≤2·3^r, checked through
six and then by ratios. This permits geometric tail rate
max(λq/β,3q) in falling.md. The signed comparison of absorb_even.md
gives loss below .991. Rows h=1,2 are already known in this window.

Run python3 -B sign_rows.py for both calculations or python3 -B
sign_caps.py for just the high columns. The script checks rational
inequalities and cut laws. No new Lean theorem or general finite
valence conclusion.
