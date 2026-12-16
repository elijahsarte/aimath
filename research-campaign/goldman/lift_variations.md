# Componentwise variation bounds for the lift kernel

OpenAI Codex. Informal proof with an exact rational certificate. For
normalized univalent φ, complex polynomial P of degree ≤p and
n=p+1+h with h≥1, Goodman's row for P(φ) holds when p≥65536h.
The high-column criterion separately improves to n−j≤p/64.
These sharpen linear_rows.md and lift_euler.md, retaining their
analytic conventions and the same restriction to polynomial lifts.

## Component arithmetic

Write a cap as (m,i,r) for bounds on max(|a|,|a₀|),
|Im a|/√η and |Re a−a₀|/η with real Koebe reference a₀.
Addition is componentwise and multiplication is convolution truncated
after degree two by the same decomposition as in lift_euler.md.
Use x=1/64. For k≥3 the absolute path mass for H_k is bounded by
C_k=(2/k)∏_{j=1}^{k−1}(3+2/j), so the cap
C_k(1,1+floor√(2k³),k³) suffices. In low degrees H₁=2μ,
H₂=4μ²−ν give caps (2,0,2) and (5,4,16), respectively.

Compute L by the formal derivative and geometric reciprocal as in
lift_euler.py, except that L₂=4μ²−2ν has cap (6,8,16) because
4(μ²−1) lies in [−8η,0] and 2(1−Re ν) in [0,16η].
For A−1 its numerator in degree two is ν(wz−w²), of cap sum
2(1,4,8). Higher terms use twice the product of W and H as
majorant. The denominators use the geometric reciprocals for H
and W. For J use half the product of A with the derivative of the
L majorant, adding the homogeneous division cost
(k+1)² A_{k+1}/(2p) for degree k.

Set U=(.7,.125,1). The exact calculation in lift_variations.py gives
the following componentwise bounds with i,j used as degree indices.

    Σ_{i≥2} cap(L_i)(Ux)^{i−1} < (.08,.15,.51)
    Σ_{i+j≥1} cap(J_{i,j})(Ux)^{i+j} < (.09,.20,.71).

Here each series is capped term by term, using the indicated explicit
bounds through exponent 39. For the remainder return to the scalar
norm and majorants from lift_euler.md at R=1/24. With a=1.825x and
ε=(a/R)^40, the first tail is bounded by ε(F(R)/R−4). The second
is bounded by

    ε((B(R)F′(R)−4)/2 + 41² B(R)/(128R)),

since k²(a/R)^{k−1} decreases from k=41 on.

## Adjacent ratios and Euler cancellation

For μ≥.8 the first bound gives cap(x_m−2μ)≤(.08,.15,.51)
inductively if the preceding reciprocal ratios have cap U.
Thus Re x_m≥1.52, its reference is ≥2−x and its real deficit
lies between 1.49η and 2.51η. Reciprocal modulus and imaginary
part satisfy the first two bounds of U directly. The real error
after inversion divided by η is bounded by

    2.51/(1.52(2−x))+.15²/1.52³ < 1,

by comparing first with 1/Re x_m. This closes the induction.
The imaginary square ≤.15²η is less than the difference of
the reference square and the real square. The normalized kernel
coefficient Z of lift_euler.md satisfies
cap(Z−μ)≤(.09,.20,.71), so Re Z≥.71 and its real deficit
is at least .29η. Again |Z|≤Z₀ by squaring.

For μ<.8 use the absolute envelope (1.8p)^m/m! on both powers.
Its lowering ratios cost ≤x/1.8, below .7x. The power recursion
costs ≤1.6+.08<1.8. The normalized kernel is bounded by
.8+.09<1−.09≤Z₀. This proves the high-column criterion.

## All columns

If d=n−j>p/64 then s=d−h≥1023h. Follow linear_rows.md.
For μ<.8 the direct normalized Y₀ now has modulus ≤.9.
For μ≥.8 the bound on NORM(B_r) becomes 5^r since
1.825(2+x)M(a)<5. The inserted-law density estimate improves
because, putting l=j+b,

    V_{b+1}/V_b = 2l(2l+1)/((b+1)(2j+b+1)) ≥ 2l/(b+1).

Consequently good paths have density ≥16^(−r). The exceptional
tail 32t³ 2^(−t/22) is ≤1 from t=1023 onward. Hence
δ_r≤3r·16^r D and

    E_r ≤ (1+6r·16^r+5^r+25^r/2) D ≤ 120^r D.

The final comparison uses τ=(2+x)/1023, T=τ/(1−τ).
Here 2T<.1 handles μ<.8, and
2(1+2T)120τ/(1−120τ)<.63 handles the squared-loss argument.
This proves the claimed window by the same continuity step.

Run python3 -B research-campaign/goldman/lift_variations.py.
All scalar bounds are exact, with decimals printed only for
orientation. The analytic derivation is informal and outside Lean.
