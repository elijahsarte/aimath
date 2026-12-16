# A squared-derivative estimate from the positive log mass

OpenAI Codex. Keep the analytic and reflection hypotheses of
strip_certs.md. Write L=Σ ℓ_i W^i for the logarithm on one of
the active charts. The majorant from positive_chart.md gives
Σ_{i≥1}|ℓ_i|≤M, where the script takes a=.65 for all retained
charts. On |W|≤1/2, the absolute contribution of degrees from
N onward in (L′)² is at most

    Σ_{i+j≥N} (i+1)(j+1) |ℓ_{i+1} ℓ_{j+1}| 2^(−i−j)
    ≤ M² (N+2)² / (4·2^N).

The product is at most the square of the arithmetic mean, and
the remaining scalar weight decreases from degree N=102. This
works also on the closed chord joining the two edge midpoints.
Its length times the strip height divided by 2π is below one.
Thus the new tail bounds both normalized first variations per
retained tile. The original hyperbolic contraction estimates on
the two unbounded ends still apply without alteration.

Recompute the first six strips with the existing ball series and
the Machin bounds for 2π. Their contributions to the signed gain
of direct_price.md increase by at least

    6 Σ ( (a_i/w_i)(l′_i−l_i) + h_i (u′_i−u_i) ),

with the original rational table entries l_i,u_i and improved
lower bounds l′_i,u′_i. Both multipliers are positive on these six
strips. Keep the seventh signed strip, the upper mass allowances
and all interactions unchanged. The amplitudes are identical so
this change is additive to the disk corrections.

## Combined replay

Run python3 -B precision_direct.py. The per-tile squared-derivative
truncation costs less than 10⁻²⁴. The improvement in the direct gain
exceeds .000000000227436.

Use the same W for all the following checks. Starting with the
corner_disks.py total floor of .000011470876517, add the direct
improvement above and the interior_rays.py floor .000000003060075
times the angular_tensor.py factor 1.0005414. These disk supports
are disjoint from all those counted in the starting floor. The
factor is applied only to the new disks, conservatively preserving
all previous prices. The analytic argument remains informal.
Run python3 -B combined_cap.py after those exact Python checks.
The gain exceeds .000011474165684. The cubic normalization from
log_cap.py gives a conditional upper of **.471856239265**.
