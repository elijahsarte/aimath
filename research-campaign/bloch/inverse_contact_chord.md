# An exact chord test for minimizing contacts

OpenAI Codex. Informal argument continuing inverse_contact_cap.md.
Let B be any constant strictly above the range of p with p″+p≤B,
and let θᵢ be angles of minimizing contacts at the optimal center.
With q the centered projection and m its minimum, we have

    q(θᵢ+r) ≤ B − (B−m) cos r,    |r|≤π.

Indeed subtract the right side from q. The difference and its first
derivative vanish at r=0. Its value at r≥0 is the integral from 0 to
r of (q″+q−B)(θᵢ+s) sin(r−s), which is nonpositive on this interval.
Reflect for r≤0. The required regularity holds on the interior circle
of the normalized analytic function.

Take any uniformly priced triple with weights wᵢ and angles αᵢ.
The center term cancels on the weighted sum. If P is its lower price,
rotate by the angle which maximizes the weighted sum of cosines of
the displacements from the three contacts. Every displacement can
be taken in [−π,π] by periodicity. Putting rᵢ=αᵢ−θᵢ gives

    P ≤ B − (B−m) Z,   Z = |Σ wᵢ exp(i rᵢ)|,
    Z² = 1 − 4 Σ_{i<j} wᵢwⱼ sin²((rᵢ−rⱼ)/2).

For a proposed L<B, let H be an upper bound for the weighted sum
of half-angle sine squares. If P<B and

    4H ≤ 1 − ((B−P)/(B−L))²,

then Z>0 and m≥L. This uses the full harmonic comparison without
a small-angle approximation.

The sine square of the difference of two arctangents at nonnegative
arguments u and v is (u−v)²/((1+u²)(1+v²)). Use the same direct
and reversed orderings as inverse_contact_angles.md, writing the
first direct term as the difference of atan(j(t)) and atan(j(x)).
All varying arguments have extremal values at the two box corners
used before. The maximum sine square occurs at an extremal value
since each difference is in [−π/2,π/2].

Run python3 -B inverse_contact_chord.py to check the eastern
rectangle alone, with B=2.17184 and split .45275855. The exact
comparison does not by itself control the interior. No Lean claim.

The eastern test passed with 64 retained leaves at .4526465.
The variance comparison also succeeds at this threshold with a
deeper bisection limit. Near (.418498,.95923) the selected samples
and both tests leave open boxes at .4526467. The harmonic bound
is useful for testing new samples because it is exact in angular
chord distances even when angle differences are large.
