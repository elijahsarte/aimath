# Continuous rescaling of residual contrasts

OpenAI Codex. Informal inequality under the assumptions of
price_shift.md. Use the notation there, with v=q−p for any
integer p constant across vertices of positive residual degree.
In particular p can vary arbitrarily on the isolated vertices.
Every unknown edge sees exactly the same difference for v and q.

The polynomial obtained by evaluating the upper Gram price at
(q+t v)/S must be nonnegative for every real t. Its coefficients
in the basis (1,2t,t²) after subtracting the lower loss bound are

    f = m F − 2 L,   b = m P − 2 L,   c = m Q − 2 L.

Therefore f,c≥0 and b²≤fc. This includes c=0 by requiring b=0.
For large coefficients compare |b|/f with c/|b| by successive
Euclidean divisions, inverting and swapping the sides each step.
The strict inequality is tested without forming 256-bit products.

First test the direction from price_shift.md. Next make Q small:
for the matrix U whose columns indicate the active set and the
individual isolated vertices, solve

    (UᵀAU)z = UᵀAq

and take p=U times a componentwise rounded trial for z. This
approximates the least-square projection in the A inner product.
The argument requires no accuracy of the floating solve because
p is exactly constant on the active sites. With the checked bounds
|pᵢ|≤2³⁵, |qᵢ|≤2³² and |Aᵢⱼ|<2¹¹ all entries of Av are below
2⁵² in magnitude, so 64-bit products and sums for the coordinates
are safe. The final dot products below 2⁹⁴ and the loss charge from
price_shift.md fit 128-bit signed arithmetic even after scaling.

Run python3 -B price_plane_audit.py. It checks 26,859 discriminant
decisions against Python arbitrary-precision products and 3,948
homogenized identities with arbitrary inactive coordinates. Run
python3 -B price_plane.py to reproduce the full profile prices.
For profile 14 one further representative and whole list is
removed by the projected direction, beyond the shift test. There
remain 4,371 representatives, 2,487 lists and 31,745,571,935
recursive outputs before intersection with energy. Neither
the number of distinct completions nor full existence follows.

## Energy overlap of the new exclusions

Run python3 -B price_intersection.py after the baseline check
price_energy.py --cross. It reproduces the exact 7,312 return
codes in deterministic candidate order, then projects those codes
onto the list numbers for the two intermediate cutoffs. The 16
whole lists lost since the 2,503-list stage include 12 energy
successes with one-based filtered numbers

    594 1364 1399 1730 1836 1928 2643 2953 2960 3098 3106 3813

Of the 12, eleven were newly excluded by the first contrast
amplification and one by projection. This reduces the combined
upper bound from 2,246 to 2,235 and then to 2,234. The energy
and price witnesses are still permitted to be different.

The profile 9 replay finished for all 16,540 lists, 130,811 fixed
assignments and 26,359 representatives. Eight line and eight projected
exclusions reduce the 9,650 surviving lists to 9,643. The survivors
comprise 14,426 representatives and 28,632,376,365 recursive outputs.
Energy overlap was not tested here.
