# Rotation inside the integrated contact bound

OpenAI Codex. Informal analysis under the hypotheses of
inverse_contact_dense.md. The same nineteen pairs give the affine
bound there with constant 1.974251. We can save a little more by
rotating the sampled triangle inside the varying curvature estimate.

Write the contact directions as π/2+g, α, −π/2−g and the sample
directions as π/2+g′, β, −π/2−g′ in their respective midpoint
coordinates. Thus α and β are arctangents of the corresponding
cotangents from inverse_contact_crosscap.md. Let a,w,c be the
sample weights in this order. Uniform sample prices allow an
additional rotation of the sample by −l(β−α), where l=7w/8.

If r and s bound |g′−g| and |β−α|, the sum of the weighted squared
displacements of the two outer rays is bounded by

    V = (1−w)(r²+l²s²) + 2|a−c|rls.

This uses cancellation of the cross terms. The middle arc now ends
at lα+(1−l)β and has length z≤h=(1−l)s. Bound its starting and
ending absolute angles by A and H, respectively. Use the same
arctangent upper polynomial as in inverse_contact_wider.md on
the cotangents in absolute value and on the tangent differences.
The rectangle there ensures the arctangent branches are correct.
The polynomial increases since its derivative is 1−x²+x⁴>0.

Suppose the centered projection q has minimum m below L. Put
C=1.974251+λ(L−.47) with λ=3.132790. At fraction t of this arc,
harmonic comparison at the two outer contacts gives

    q″+q ≤ C + λ(B−L)(g²+((1−t)A+tH)²)/2

as in inverse_contact_integral.md. In the formula for q at the
endpoint use the exact kernel z sin(z(1−t)). For the constant
part C−m this integrates to 1−cos z. For the nonnegative variable
part bound the kernel by z²(1−t). Its contribution is at most

    λ(B−L) h² W/4,    W=tan² g + A²/2 + AH/3 + H²/6.

The total upper estimate for the uniform price P is therefore

    m + (B−m)V/2 + w[(C−m)(1−cos h) + λ(B−L) h² W/4].

Both r+ls and h are below one and V≤(1−w)(r+ls)². Hence this
strictly increases in m. Substitute L and use the degree-six
upper Taylor polynomial for 1−cos h, valid by alternating signs
on this interval. C>L makes the substitution valid.

Run python3 -B inverse_contact_rotate.py for reconstruction.
With L=.4527465 the eastern rectangle passes on 43 ordinary
and 50 rotated leaves. At .4527466 a box near (.386934,.988724)
remains. Retain the prior .452758 western and interior tests
and the shifted and Hermite band bounds. The global comparison
is conditional. Exact Python component replay used the already
validated tables, recomputing the transferred and joint prices,
the curvature bound and the new eastern cover. No Lean promotion.
