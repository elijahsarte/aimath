# A linear excess range for all columns of polynomial lifts

**Author: OpenAI Codex. Informal analytic proof with exact checks.**
For every normalized univalent φ and every complex polynomial P of
degree at most p, Goodman's inequality holds for P(φ) at n=p+1+h
whenever h≥1 and p≥2²² h. The first excess row h=0 already follows
by the inverse coefficient theorem. This is a restricted result for
polynomial lifts. No lower-column assumptions are used.

Use the slit approximation, rotation and notation of lift_euler.md.
Set H=φ/z. Test a column j, write s=p+1−j and d=n−j=s+h.
If d≤p/2048 the Euler lemma applies. Otherwise s≥2047 h.
We address this latter case below. The two series will be treated
differently. We keep the exact direct powers, expanding only inverse
powers as positive path integrals with a phase.

## Normalizations

Use the phase convention in which Koebe K=z/(1−z)² corresponds to
constant driver one. For each t, let α_t be the expectation of the
path phase Z_t in singleton_paths.md under its size-t inverse path
law, including the random path and its integration variables.
Thus [X^{j+t}]u(X)ʲ=(−1)^t V_t α_t where u=φ⁻¹ and

    V_t = j/(j+t) binom(2j+2t,t).

For 0≤r≤h put N=p+1+r, q=h−r and define

    W_r = binom(2N+q−1,q),
    Y_r = [z^q] H(z)^N / W_r,     Z'_r = α_{s+r} Y_r.

By subtracting the omitted tail of u(X)ʲ before composing with φ,
the column value up to a global sign and division by V_s W₀ is

    Σ_{r=0}^h (−1)^r t_r Z'_r,      t_r=V_{s+r} W_r/(V_s W₀).

The target in these units is Σ (−1)^r t_r, by the Koebe interpolation
in growing_rows.md. Successive ratios satisfy

    t_{r+1}/t_r = q(2N+q)/((s+r+1)(N+j+1)) ≤ τ=(2+1/2048)/2047.

In particular T=Σ_{r≥1}t_r≤τ/(1−τ).

## Direct powers

Rotate so φ₂=2μ, 0≤μ≤1, η=1−μ. Work with η>0 since equality for
the constant driver is known. The direct power estimates of
lift_euler.md apply throughout as q≤N/2048. Thus |Y_r|≤1.
If μ<1/2, then |Y₀|≤3/4 since h≥1. The total modulus is then
≤3/4+T<1−T, as desired. Suppose now μ≥1/2. All Y_r are nonzero.
The first ratio for Y₀ relative to Koebe equals μ, and all others
have modulus at most one. In particular for A=Z'₀,

    D=1−|A|² ≥ 1−μ² ≥ η,      D≥1−|α_s|².

Write B_r=Y_r/Y₀. In the norm of lift_euler.md with reference one,

    NORM(B_r) ≤ 7^r.                                             (1)

Indeed at a step r<h, divide [z^{q−1}]H^{N+1} by [z^q]H^N.
The result is q/(N x_q) times

    R = Σ_{i=0}^{q−1} H_i [z^{q−1−i}]H^N / [z^{q−1}]H^N,

where x_q is the scaled adjacent ratio of the direct power in
lift_euler.md. Divide this formula by its Koebe value. NORM(1/x_q)≤3
and its Koebe denominator x_q^0≤2+1/2048. Each lowering in R
costs at most 3/2048. Thus NORM(R)≤M(3/2048) in the majorant there.
The Koebe value R₀ is at least one. This bounds the norm of the
step by 3(2+1/2048)M(3/2048)<7. Multiply the step bounds.

## Comparing inverse path laws

For 1≤r≤h set t=s+r. Compare the size-t law with the following
probability experiment. Sample a size-s path and its integration
variables, add r independent uniforms and interleave them in
decreasing order as singleton jumps. Forget the marks. The new
phase expectation is μ^r α_s. The density of this inserted law
relative to the size-t law is constant on each path and equals

    r! V_t T_r / [2^r V_s ∏_{l=0}^{r−1}(j+s+l)],

where here T_r denotes the sum of insertion ratios over all ways
to mark r singletons on the path. Indeed deleting the marks leaves
exactly the size-s density. Moving the marked singleton jumps to
the end contributes the insertion ratio of growing_rows.md, and
removing the final r factors gives the denominator above. All r!
orders of the independent uniform labels are possible.

On paths with m≥t/8 singletons we have T_r≥binom(m,r). Each step
V_{a+1}/V_a is at least (j+a)/(a+1). Since r≤t/16, the displayed
density is at least ((m−r+1)/(2t))^r ≥ 32^(−r). By the eight-block
estimate of cut_interpolation.md the exceptional probability under
the size-t law is at most 8·2^(−t/22). That probability estimate
used only the cut probabilities, so also holds down to t=2047.

Take an independent size-s phase Z_s. The nonnegative loss
1−Re(conj(Z_s) Z_t) has expectation δ_r=1−Re(conj(α_s) α_t).
On the good paths dominate by 32^r times the inserted law, dropping
the restriction afterwards. On each exceptional path the conditional
expected loss is at most 4t³η by the phase estimate (2) of
singleton_paths.md and the squared triangle inequality. Therefore

    δ_r ≤ 32^r(1−μ^r|α_s|²)+32t³ 2^(−t/22)η
        ≤ 32^r(D+rη)+η ≤ 3r·32^r D.                            (2)

The middle inequality holds by the test at t=2047 and the
consecutive ratio thereafter. Only comparison of nonnegative losses
uses the domination. There is no claim of pathwise phase agreement.

## Assembly

By (1), |1−Re B_r|≤7^r η and |Im B_r|≤7^r √η. The complex number
conj(α_s) α_{s+r} has modulus at most one and imaginary part bounded
by √(2δ_r). Consequently

    E_r = 1−Re(conj(A) Z'_r)
        ≤ D + δ_r + 7^r η + 7^r √(2δ_r η)
        ≤ D + 2δ_r + (7^r + 49^r/2)η ≤ 256^r D.

Here 1−|Y₀|²≤D, and the last inequality follows by (2), first at
r=1 and then by comparing each summand's growth rate with 256.
For r,l≥1,

    1−Re(conj(Z'_r) Z'_l) ≤ 2(E_r+E_l).

To see this, express each loss as half the squared distance plus half
the sum of the two squared-norm deficits, using A as intermediate
point for the squared distance. Expanding the square of the target
minus the squared modulus of the actual signed sum therefore gives
a lower bound

    D − 2(1+2T) Σ_{r≥1} t_r E_r
    ≥ D (1−2(1+2T)·256τ/(1−256τ)) > 0.

The target itself is positive. Passing to limits by continuity of
the coefficients proves the stated non-strict inequality for all
normalized univalent φ.

Run python3 -B research-campaign/goldman/linear_rows.py. The rational
endpoint inequalities, 53,100 exact shuffle-law checks, and 2,400
column and mass checks passed. The analytic steps and unrestricted
lift range in this window have no new Lean certification.
