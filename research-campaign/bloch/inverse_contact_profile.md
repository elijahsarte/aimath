# Finer angular supports for the two sample arcs

OpenAI Codex. Keep the analytic assumptions and the comparison
of inverse_contact_pairmean.md. The proof uses simultaneous
bounds at eight angles. This permits substantially larger
multipliers of the perpendicular constraint E≥S and the
middle value H. Each functional has 42 derivative supports.
All numbers for the supports and multipliers came from
numerical optimization and are checked as rationals.

| Angle t | d | Upper bound P |
|---:|---:|---:|
| 0.088941 | 89 | 23.3414 |
| 0.090937 | 91 | 23.2280 |
| 0.092933 | 93 | 23.1825 |
| 0.094929 | 95 | 23.0725 |
| 0.096924 | 97 | 22.9599 |
| 0.098919 | 99 | 22.8897 |
| 0.100914 | 101 | 22.6246 |
| 0.102909 | 103 | 22.3764 |

The angles θ=2 atan(d/2000) differ from t by less than
10⁻⁶. The first four entries after each upper bound are
λ,μ,η,χ scaled by 10⁹, then the 42 complex pairs in the
same scale. The script checks

    1<λ<3500,   0<μ<300,   |η|<25,   |χ|<25.

For k≥360 the moment approximations are zero. The absolute
value of the remaining normalized coefficient is bounded by

    k(1+k/400) + 3500/(k+1) + 300 + 25·2 + 25 < 2k².

Indeed the H term contributes at most 1 per unit of μ by
combining the two perpendicular terms as one vector of norm
at most k, and the slope term uses at most 2 per unit of η.
Apply the squared tail estimate with 43 terms including
the remaining normalized coefficient. The separate k=2
estimate and all outward rounding are unchanged.

In the angle interpolation multiply the derivative remainder
and the replacement error for θ by 25. Keep the covariance
bound with the actual maximum of |η₁−η₂| across successive
nodes. The lower bound with a common angle tangent and both
outer displacements is the one in inverse_contact_pairmean.md.

Run python3 -B inverse_contact_profile.py for reconstruction.
The exact Python eastern component using the prior validated
input rechecked eight complex prices and the partition at
.4527505. This gave 45 ordinary, three midpoint, 18 earlier
integrated, zero separately rotated, two second-arc and 15
joint leaves. At .452751 a box remains near (.38928,.99091).
The higher global comparison is conditional on the earlier
western, interior, shifted and Hermite tests and analytic
assumptions. No Lean promotion.
