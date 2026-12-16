# Pricing the vertex-ray disks by harmonic degree

OpenAI Codex. In disk_blocks.md take the disk in physical flat
coordinates, with center at the point chosen in interior_rays.md.
Write ζ for centered coordinates in the inverse tile chart and
w for the physical displacement. With s,j,o as in disk_credit.md,

    κ=−i (−1)^o n^(s+j),
    w=κ ζ for even parity,    w=κ conj(ζ) for odd parity.

Thus if h_m is the translated coefficient of L″ in the inverse
chart, the corresponding physical logarithmic Hessian coefficient is
κ^(−m−2) h_m for even parity, with h_m conjugated for odd parity.
This follows by differentiating either L(w/κ) or the analytic
function conj(L(conj(w/κ))). Multiplication by 2β=x−y+2ib gives
the harmonic forcing coefficient Γ_m from disk_credit.md.

Use the first eight such modes with the exact energy formula of
disk_blocks.md. The ball enclosures for h_m and the five alternatives
per tile are unchanged from interior_rays.py. For m=0 use twice the
lower square of Re Γ₀ as numerator. Otherwise take the nonnegative
part of the lower bound on the combined real numerator. Divide
by the upper bound on D_{m+1}, known positive. Round each lower
credit down to a multiple of 10⁻³⁰. No spectral divisor is needed.
This trial replaces the previously priced ray disks on the same
supports. It cannot be added on top of those prices.

Run python3 -B ray_blocks.py. Exact Python arithmetic gives a
guaranteed combined credit for the new ray supports above
.000000003088036 using the five alternatives of interior_rays.md.
Together with the terminal support baseline and the direct price
improvement, this gives a conditional upper **.471856239253**.
The full reflected chart argument and the disk theorem are informal.
