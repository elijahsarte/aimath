# Compensating shear by reducing strip width

The deformation can also move each strip slightly in its normal
direction. Under the reflected development and Green comparison
assumptions of strip_certs.md this leads to the conditional upper
**.471859721523**. The following argument is informal.

Keep the strip enumeration and incidence certificate of strip_weights.md.
Use signed shear amplitudes a in millionths with absolute values

    2862, 2730, 995, 0, 0, 2500, 0.

In the original horizontal frame multiply the primitive for each
individual strip indicator by the displacement vector (a,−βa²),
where β=.7501. Use the opposite sign of a for its mirror, so the
normal displacement has the same sign on both strips. Each primitive
is normalized to zero at the origin. The derivatives vanish throughout
the central triangle, which keeps the original normalization there.
The field is continuous and locally Lipschitz by the primitive argument
of strip_certs.md. Include the other two rotations as before.

On a face with active amplitudes aⱼ and tangent/normal pairs (uⱼ,vⱼ)
related by rotation, the deformed derivative in the flat frame is

    A = I + M − β Σ aⱼ² vⱼ vⱼᵀ,     M = Σ aⱼ uⱼ vⱼᵀ.

The operator norm of A−I is less than .01, so the entire straight
homotopy is orientation preserving. The double-branch angle argument
and the convex triangle inverse argument from mirror.md apply.
Normal displacement changes only the face matrices in these arguments.
The tensor and radius checks are evaluated directly on A.

To explain the choice of β, one strip contributes a circumradius
ratio 1+(3/8−β/2)a²+O(a⁴). The transverse correction cancels the
quadratic increase near β=3/4. The actual proof uses the exact finite
amplitudes without discarding any term. strip_width.py checks all
106 possible patterns, verifying positive determinant, circumradius
ratio at most one and

    det(A) A⁻¹ A⁻ᵀ − I + M + Mᵀ ≤ Σ Kⱼ aⱼ² I.

Here Kⱼ is .75012 except in strip family 3 where it is 1.12312.
Crucially the subtracted linear parts are only the shears M, since
the normal displacements are already quadratic. All their effects are
included in the tensor comparison. A direct multiplication by the
squared determinant in the circumradius check avoids square roots.

Use the same variation floors and mass bounds as strip_weights.md.
The resulting logarithmic gain is at least
6 Σ (lⱼ aⱼ − Kⱼ mⱼ aⱼ²) with positive magnitudes on the original
negative-variation strips. There is no shape penalty. It exceeds
.00000409429. Run python3 -B research-campaign/bloch/strip_width.py
after strip_family.py. The exact inequalities use rational arithmetic
and Q(√3). Floating values are diagnostic. No new Lean claim.
