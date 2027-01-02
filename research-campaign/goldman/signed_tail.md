# Keep the signs when pairing column losses

OpenAI Codex. Informal theorem. At n=p+1+h, h≥1, **p≥1024h**
suffices for the Goodman row for every complex polynomial lift of
a normalized univalent function. Use linear_rows.md, lift_variations.md
and parity_paths.md with the following refinements. As before h=1,2
are covered by the earlier two rows, and the high-column criterion
removes d≤p/64. Hence take h≥3 and d>p/64 throughout.

## Direct coefficients

Now x=1/1024. With a=1.825x the nonlinear ratio tail is below 1/8.
At μ<.8 the direct factorial envelope may take 1.726 in place
of 1.8, so |Y₀|≤.863³. Otherwise Re x_q≥1.475 and the direct
reciprocal cap is (.68,.058,.73) as in parity_paths.md.
Here M(a)<1.008, so the step cap (2+x)(.68,.058,.73)(1.008,.008,.008)
is at most (1.38,.13,1.5). Thus NORM(B_r)≤3.1^r and its imaginary
component is ≤.13r·1.38^(r−1) ≤ .13·2^r by checking r=1,2,3
and subsequent ratios.

## Opposite-parity concentration

Use the following three ranges, denoted by the displayed s/h lower
bounds a₀ (independent of the power-series radius a above).

| range | a₀ | singleton fraction | λ | b | M |
|---|---:|---:|---:|---:|---:|
| d≤p/16 |15|1/2|2.5|5|6.25|
| p/16<d≤p/8 |63|1/2|2.5|5|6.25|
| d>p/8 |127|1/5|5.3|8|13|

For t=s+r in either of the first two ranges the probability of a
missing internal cut i is (t−i)/(2j+t+i). Sum over 1≤i<t,
include a dummy position of probability zero and divide by t.
The result is ≤t/(4j), hence ≤1/60 or ≤1/28 respectively.
Let μ₀ denote that upper bound. If fewer than t/2 singletons occur,
there are more than t/4 missing cuts. Applying Markov to w raised to
their number and AM-GM to the t independent factors gives

    Pr(exception) ≤ (((1+(w−1)μ₀)^4)/w)^(t/4).

Take w=16 or 8 respectively. Then 4t³ Pr(exception)≤.02 for
t≥45 or 189, by the endpoint and subsequent ratios.
For the third range use parity_paths.md's parity argument at t≥381.
It gives the same exceptional loss coefficient. Outside these sets the
displayed λ works by the preceding insertion-density proof.

Because 1−μ^r |α_s|² ≤ r(1−μ²|α_s|²) ≤ rD, the loss
δ_r is at most (rλ^r+.02)D. Hence E₁/D≤
1+λ+.02+1.5·5/9+.13·3<b. For r≥2,

    E_r/D ≤ 1+2rλ^r+.04+3.1^r+.01·4^r ≤ M^r

by checking r=2 and the rates. This uses Young's inequality to
absorb the mixed imaginary term as in linear_rows.md.

## Signed comparison

Put c=16,8,1 respectively. Use τ=2.001/((2−1/c)a₀).
Indeed the exact adjacent t_r ratio from linear_rows.md has
N+j+1=2N−s−r+1, and s+r≤d. For c=1 just use N+j+1≥N.
Thus t_r≤τ^r. This also gives .863³+2τ/(1−τ)<1 as needed
for μ<.8.

In the squared target minus the squared column modulus, same-parity
terms have nonnegative loss. Retain the leading diagonal D.
Set O=bτ+(Mτ)³/(1−(Mτ)²), E=(Mτ)²/(1−(Mτ)²).
These bound the odd and positive even sums of t_r E_r/D.
The leading term interacts negatively only with the odd sum.
Every other negative pair has loss ≤2(E_r+E_l), with one
positive even and one odd index. Hence the total negative
contribution divided by D is at most

    2(O+2(τE+τ²O)/(1−τ²)) < .96

in every range, completing the comparison.

Run python3 -B research-campaign/goldman/signed_tail.py for
exact bounds. The analytic argument has no new Lean certification.
