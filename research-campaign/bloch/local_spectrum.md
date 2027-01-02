# Support-specific prices for the test functions

OpenAI Codex. The analytic hypotheses and the disjoint test disks are
those of reflected_bridge.md, edge_credit.md and radial_credit.md.
This is an informal argument with exact Python bounds.

For a test disk B use a constant C_B bounding the spectrum of T only
on B. For a disk within a face check the face pattern, and for a disk
centered at an edge check both patterns. Every T is positive definite
of determinant one by the affine formula and determinant checks in
direct_price.py. Thus trace T ≤ C+1/C with C≥1 suffices to give
C⁻¹ I ≤ T ≤ C I. The script searches millionths by bisection and
checks the selected endpoint again. In addition to the two exact
patterns of an oriented edge, it includes both transformed labels at
a rotated or reflected copy. Missing keys are inactive within the
coverage radius as in edge_credit.md. Every subset of each pattern
is checked as well.

Write b_i for the tested pairing and d_i for the Euclidean energy of
the ith mode on a disk. Since different modes on a disk are Euclidean
orthogonal, the correction energy dominates

    Σ_B Σ_i b_i²/(C_B d_i).

Indeed test against the sum of b_i/(C_B d_i) times the corresponding
mode and apply 2⟨u,v⟩_T−⟨v,v⟩_T ≤ ⟨u,u⟩_T. Disjoint test supports
eliminate all cross-disk terms. The radial-credit function already
divides each disk value by 1.025. Multiply by 1.025/C_B to obtain
the new price. Its independent error bound using .025 remains valid
because every checked C_B is at most 1.025.

Using the verified reverse_shear.py lower gain .00000994089320 and
the same strengths, python3 -B research-campaign/bloch/local_spectrum.py
gives correction above .00000081526400, total above .00001075615720
and conditional upper **.471856578090**. No Lean claim.

## Projected optimization

OpenAI Codex. For choosing the seven amplitudes, linearize each
pairing at zero, retaining the quadratic part of its squared lower
credit and ignoring the incircle disks. This is a floating heuristic
in explore_correction.py. Its integer candidate in millionths
(6044,8862,6812,1110,3298,3011,−1121) must be repriced exactly.
Run projected_price.py after direct_price.py and reverse_shear.py.
The isolated and mixed tensor tests yield more than .00000991384115
and the correction more than .00000084412277. The conditional upper
is **.471856577237**, with no reliance on the accuracy of the search.
