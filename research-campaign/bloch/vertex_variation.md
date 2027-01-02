# A residue formula for the first variation at branch vertices

OpenAI Codex. Informal lemma for the triangular deformation. Work
on a compactly supported continuous piecewise C¹ displacement V
in flat coordinates on the source of the reflected map F. Values on
the two chart sides of a shared edge must agree. Assume finitely many
pieces on its support, bounded flat derivatives, and V zero near the
source pole. The values of V on different sheets of the same flat
position may differ. For the conductivity of F+tV take the first
variation of the direct gain, with area divided by 2π as in flux.md.
It is exactly

    −sum over branch points s of Re(V(F(s)) Res_s ((L′)²/F′)),

where L is a local holomorphic primitive of the logarithmic
derivative −1/z, so that Re L=R up to a constant. The value V(F(s))
is the displacement at the source point s in its flat chart.
Equivalently use the complex numbers in the fixed physical flat frame.

Indeed in a chart write T_t as the determinant of I+tDV times
its inverse times its inverse transpose. At t=0 the derivative of
the direct gain is the integral of S:DV, where

    S = 2∇R ⊗ ∇R − |∇R|² I.

This tensor has zero divergence on every regular flat chart because
R is harmonic there. Differentiation under the integral is justified
by bounded DV and the finite log energy on the compact support away
from zero. On the source cut out small preimages of target disks
about each branch value, parse into regular pieces, and integrate
by parts. Contributions along shared chart edges cancel by continuity
of V and of the derivative of the local inverse on that sheet.
At the outer boundary the displacement vanishes.

In complex coordinates the stress times a unit normal n is
the complex vector conjugate((dL/dw)² n), where w=F(z).
On the positively oriented circle of radius r about the branch
value, n times arclength is dw/i. After summing the sheets the
boundary contribution for the constant displacement at the branch is

    Re(V(F(s)) ∮ ((L′(z))²/F′(z)) dz / i)/(2π).

The actual normal of the excised domain has opposite sign.
A branch of order d has |dL/dw|=O(r^(1/d−1)). Replacing the local
displacement by its value at the vertex costs O(r^(2/d)) because
its error is O(r) and the arclength is O(r). The residue theorem
now gives the formula. At a regular point the residue vanishes.

For a simple branch F=v+c(z−s)²+O((z−s)³), the vertex contribution
is −Re(V(v)/(2c s²)). Thus a compactly supported variation of a
flat face away from branch points has zero linear direct gain.
The linear optimization can instead use loads on the branch
vertices, subject to the affine triangle shape constraints.
This does not yet compare finite deformations or compute the
loads for the reflected chart.

vertex_variation.py checks the stress and orientation arithmetic on
2,009 rational directions and 6,875 radial polynomial tests for the
local two-sheet model. These checks accompany the informal proof.

## An obstruction to preserving unit circumradius with finite support

A compactly supported change of the vertex positions cannot preserve
all the unit circumradius bounds unless it is trivial. Suppose each
face remains positively oriented and deforms affinely, with shared
edge positions agreeing. Sum the signed areas of all faces in a
finite patch containing the support. The sum is constant by the
shoelace formula. Each oriented interior edge appears twice with
opposite orientations and the unchanged boundary determines the sum.
This works on the reflected surface even when images overlap.

A triangle of circumradius at most one has area at most the original
equilateral area, with equality only for an equilateral triangle of
circumradius one. Consequently every face in the patch must remain
congruent to its original image. Orientation fixes the vertex on the
appropriate side once two edge endpoints are known. Propagating from
the unchanged exterior across adjacent faces fixes the entire patch.
This rules out a finite vertex optimization with all the original
shape constraints. The residue formula can still apply to finite
truncations with explicitly relaxed radii, or help design infinite
deformations whose support crosses the patch boundary.

Here is a rational shape comparison. In an orthonormal frame with the
first unit edge horizontal write the Gram entries of the affine
deformation as x,y on the diagonal and b off it, and D>0 for its
determinant. Thus xy−b²=D². The product P of the three squared
edge-length ratios satisfies

    16P = x((x+3y)²−12b²) = x((x−3y)²+12D²).

The circumradius squared relative to the original equals P/D².
If x≥4D/3 the identity gives P≥D³. Otherwise 3y≥3D²/x>x.
Replacing y by D²/x in the square decreases it. With a=x/D the
remaining difference divided by D³ is

    a³+6a+9/a−16 = (a−1)²(a²+2a+9)/a.

Equality is possible only at x=y=D and b=0. In the first branch
equality would require x=4D/3 and x=3y, contrary to xy≥D².
In particular P≤D² implies D≤1, with D=1 only for a rotation.

## A quantitative shape constraint

There is also a direct constraint on the flat derivative. For
vertices p₁,p₂,p₃ on a circle of radius ρ about c,

    sum over i<j of |p_i−p_j|²
      = 3 sum_i |p_i−c|² − |sum_i (p_i−c)|² ≤ 9ρ².

On the other hand the sum for an affine image of the original
equilateral triangle of circumradius one is (9/2)‖A‖²_F. This is
because the sum of the three outer products of its oriented
edge vectors equals (9/2)I. If A=I+DV and the deformed circumradius
is at most ρ, we obtain

    div V + ‖DV‖²_F/2 ≤ ρ²−1.

For compact support on a finite patch, the integral of div V is
zero by cancellation on shared edges. Thus a uniform relaxed radius
ρ must satisfy

    ρ²−1 ≥ (∫patch ‖DV‖²_F)/(2 area(patch)).

Here the area counts each original triangle separately. This gives
another proof of the finite-support obstruction at ρ=1 and measures
a necessary radius cost for any finite deformation. It leaves open
whether this cost can be attained under the full triangle constraints.
