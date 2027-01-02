# Average the adjacent power deficits

OpenAI Codex. Informal theorem. For normalized univalent φ and
complex polynomials P of degree ≤p, consider the Goodman column j
at n=p+1+h. Write k=p−j, h≥0. This column holds for **p≥238 and
max(k,h)≤p/16**. The proof also gives the full row when **p≥80h**
and h≥1, as detailed below. The argument concerns polynomial lifts.

## Exact normalization

Use the identity and notation in lift_euler.md, so the orders of
the two uncorrected powers are k and h. Their Koebe coefficients
are binom(2p,k) and binom(2p+h−1,h) after sign adjustment.
By the factorial formula for the Koebe multiplier, the normalized
kernel value is exactly

    Z₀=(p−k)(2p+h+1)(2p+h)/(2p²(2p+h+1−k)) ≥ 1−k/p.

Here the factor d/(2p) from lift_euler.md is included in the
normalization. It suffices to bound k/p and h/p individually by x,
because each lowering in the two-variable coefficient extraction
is made on a single side. Use the following table, where U bounds
the reciprocal ratio and M=k+h. At M=0 the claim is immediate.

    M          x         U
    ≥15       1/16    (.655,.224,1.36)
    10…14     1/17    (.65,.2,1.25)
    4…9       1/20    (.65,.17,1.2)
    1…3       1/25    (.65,.17,1.2)

## Efficient tail estimates

Use the caps from log_paths.md. Call the nonlinear ratio tail cap
at Ux by L=(m,i,r) and the nonconstant kernel tail cap by J=(b,v,w),
computed with p≥200 for the Euler correction. To control series
after exponent 59, use the submultiplicative scalar norm on caps

    N(a)=a.m+a.i/10+a.r/100.

At R=.08 the scalar W series of lift_euler.md is below 1.6 using
the first 61 H caps and bound 8^j from degree 61 onward. This
bounds the scalar A series by 1+2·1.6²/.4² ≤ 34 by expanding
A−1 as in lift_variations.md. The scalar logarithmic derivative
coefficient series with derivative weights is below 62 from
8/(1−8R)². For ρ=N(Ux)/R, each tail component is bounded by

    100ρ^60 (62+34(62+61²/(400R))).

Indeed (n+1)²ρ^n decreases from n=60, and the factor 100 converts
back to any component. The script adds this remainder to each
component before all comparisons.

## Power comparison

For μ≥.86 check the reciprocal induction at U as in log_paths.md.
In step a of either power the nonlinear cap is at most sL where
s=(a−1)/(px), since each contributing monomial has positive degree.
Thus the positive saving in normalized squared modulus, in units
of η, is at least

    [(2−rs)(3.72−x−ms)−i²s²]/(2+x)².

The numerator is positive throughout by its unexpanded form and
the endpoint test. Replace s² by s in the negative term and discard
the positive rms² term. On each side the mean s is at most 1/2.
Consequently the mean saving is at least

    c=[2(3.72−x)−(2m+r(3.72−x)+i²)/2]/(2+x)².

The kernel costs at most 1+Cη relative to its Koebe square, where

    C=((w−1)(2+2b)+v²)/(1−x)².

Here the real parts are positive, w≥1 and Z₀≥1−x. The script checks
Mc>C at each minimum M. Multiplying the reciprocals of the individual
savings gives a factor at least 1+Mcη, which absorbs the kernel.

For μ<.86 use a factorial envelope with variable factors
g_a=1.72+3.4(a−1)/p. In the differential recursion, each lowering
costs at most z_a=(a−1)/(1.72p) using the preceding envelopes.
The nonlinear contribution is at most 5z_a+18z_a²/(1−3z_a)
by the logarithmic path coefficients. This is ≤g_a−1.72 by the
endpoint check. Thus power coefficients are bounded by the
product of p g_a/a. By AM–GM this costs at most

    ((1.72+1.7x)/(2−x))^M

relative to the combined Koebe powers. At z=x/1.72 charge the
extra L₂ absolute allowance as in log_paths.md. The factor above
times .86+b+1.2z B(z) is below 1−x for each range, using the
scalar A bound B of lift_euler.md. This proves the column result.

## Full row

Use the first two rows as before. For h≥3 and p≥80h the preceding
criterion covers k≤p/16, leaving s=k+1≥5h+2. Apply absorb_even.md
with the following updated constants and scripts.

At direct radius 1/80 the universal nonlinear cap becomes
(.059,.111,.361). Use factorial envelope 1.66 at μ<.8, so the
small-driver test now uses .83. At μ≥.8 direct ratios have real
part ≥1.541 and real deficit ≥1.639η. The squared saving exceeds
1.42η and T≥3η, T≥1.42hηU in the notation of falling.md. The
step cap is (1.46,.251,1.89), giving imaginary component at most
.251r·1.46^(r−1) and real component at most 1.9r·1.5^(r−1).

Use consecutive d bounds p/c for c=12,8,5,3,2,1 (last unrestricted),
with the first lower bound on s as above and thereafter s/h>80/v−1
for previous v. The coefficient numerator is now 2.013. The singleton
fractions are given in hundredths in average_rows.py. Use the previous
concentration tests with j≥max((c−1)t,241−t) in the exact recurrence.
At c=1 use the recurrence below 150 and the weight-three parity
bound from 150 onward with the indicated f replacing .12.

For b=1/f use Young with .06δ₁+.53η and take the first loss factor

    max(1.06b, 1+(1.06(b+.25)+1.89+.54)/(1.42h)).

For r≥2 retain the formula of absorb_even.md with 1.42,1.9,.316,1.46
in place of 1.52,1.75,.181,1.41. The last term follows from
5·.251²<.316, and r·1.46^(r−1)≤2^r by the first four indices
and subsequent ratios. The same truncation and signed comparison
now give loss below .975 throughout.

Run python3 -B average_euler.py and python3 -B average_rows.py.
Exact scalar checks, cut computations and 19,803 Koebe normalization
identities passed. No new Lean theorem or unrestricted valence result.
