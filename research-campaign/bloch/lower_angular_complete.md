# Conditional lower endpoint .448602291402

OpenAI Codex. This calculation concerns the holomorphic right-inverse
definition of the Bloch constant in BlochsConstant/BlochFresh/Core.lean.
It combines exact Python comparisons with analytic and geometric
arguments. No endpoint axiom or promotion in the existing project gate
is introduced.

## Analytic inputs and the conclusion they would give

Write L=.448602291402, A=.448602318309, R=.59. Use the hyperbolic
normalization reduction guaranteed_of_blochNormalized. It suffices to
consider f with f(0)=0, f′(0)=1 and (1−|z|²)|f′(z)|≤1 throughout the
open unit disk. Use the same f in both branches. Put

    P(u) = Re((f(Ru)−f(−Ru)) conjugate(u))/2,   |u|=1.

1. If some P(u)≤A, rotate to g(z)=conjugate(u) f(uz). The shifted
   samples constrain P_g(1) from above. Increasing the old constraint
   by δ lowers each dual certificate by its nonnegative multiplier
   times δ. Reflection uses −conjugate(g(−conjugate(z))), preserving
   the normalization and that same antipodal constraint. The source
   circle has center (11/80)i and radius R. The target center of the
   shifted tests is (.151−.05365573562691)i. The arguments in
   section_double_zero.md and section_derivative_disk.md bound the
   shifted projection y″+y. If the global minimum m were below L
   on an arc with cap C, variation of constants from y′=0 there gives
   y≤m cos(d)+C(1−cos(d)) at distance d<1 along the arc. For each
   endpoint lower bound B≥L, this forces
   2(B−L)/(C−L)<2(1−cos(d)). Inverting and retaining the first three
   positive terms of 2 asin(√s/2) gives the unequal endpoint test in
   unequal_affine_center.md. The 508 checks therefore imply y≥L.
2. Otherwise every P(u)≥A. This implies each of the weaker angular
   thresholds used by prior certificates. Use the balanced-triple
   parametrization and shortest-gap reduction of revisions 18, 20 and
   47 at the same radius R. Reflection in the real axis conjugates the
   function and interchanges the first two rays, allowing v≥0 because
   the normalized class and the large-antipodal hypothesis are preserved.
   A uniform lower bound L on balanced triples gives a center c with
   Re((f(Ru)−c) conjugate(u))≥L. This uses the supporting-plane and
   three-point convexity argument of RESEARCH47.md, which is a scoped
   input in VariableRadius47.lean.

In either branch every point in the target disk of radius r<L has
strictly positive outward radial separation on the chosen boundary
circle. Homotopy to a positive multiple of its unit direction gives
winding number one. By the argument principle each point has exactly
one preimage counted with multiplicity inside that source circle.
The simple local inverses agree by uniqueness and give a holomorphic
right inverse. The shifted source disk lies in the unit disk because
11/80+R<1. This is the winding reduction used in revisions 17 and 52.
Under these inputs the implication is Guaranteed(L), hence B≥L
using boundedness as in Core.lean. The analytic deductions have not
been individually kernel-verified here.

## What the integer and rational computations cover

All shifted and angular point estimates assume the inherited derivative
Taylor expansion starting with 1 and zero linear term, the normalized
coefficient bounds, sample support inequalities, primitive and derivative
tails, and Parseval and fixed-point error majorants of the radius and
conditional verifiers. In particular for f′(z)=1+Σ_{k≥2} a_k z^k,
the bounds used in joint18.py are |a₂|≤1, |a₃|≤3.2888 and
|a_k|≤34(k+2)/25 for k≥4. The inherited third coefficient
bound from RESEARCH18.md also follows independently from the sharper
certificate in coefficient_three.md. The vanishing linear coefficient
and |a₂|≤1 follow by expanding the derivative bound along a ray aligned
with each first nonzero coefficient. The sample weights and antipodal multipliers used
in the dual lower bounds must be nonnegative. Grouping coincident sample
normals uses the complex support disk as in hybrid.py. The additional
even/odd energy refinements use the tangent argument in progress.md and
the coefficient recurrence and error budgets of weighted.md.

The geometric partition is reconstructed by slab_cover.direct. Of 1,512
retained cells, 350 lie in the strip [.05,.4] × [.974995,1]. The strip
is separately checked by horizontal interpolation and a vertical step
to the antipodal edge over 73 contiguous intervals. The 1,162 remaining
cells are sorted and assigned by zero-based index modulo 32. Section 0
replays the 35-cell complement followed by the two quadratic bridges.
Section 1 uses section_one_close.py for its 37 cells. The other 30
sections have 1,088 cells. The latter replay explicitly disables the
shortcut that substitutes strip prices in reprice.

The angular interpolation assumes the inherited projection derivative
bounds and the one-sided second derivative estimate in curvature.py.
Along each interval the common rotation can move according to a smooth
velocity prescribed in moving.py. Its integration constant is arbitrary,
so both endpoint bounds hold at the required rotations and the resulting
bound is uniform for the next interpolation. At fixed v rotate instead
to freeze the third ray. The projection h then has h′(0)=0, so the proof
in angular_threshold.md gives, with endpoint h(a)≥H and |h‴|≤K,

    h(t) ≥ A + t²(b + Kt/6),    b=(H−A)/a² − Ka/6.

For a whole cell first bound H by interpolation along its v interval
and bound K on that interval and [0,a]. The polynomial lower bound
has derivative t(2b+Kt/2), so it suffices to test both t endpoints
and −4b/K if K>0 and this point lies inside. In particular the positive
gap A−L contributes even when b is negative. The final comparisons use
exact fractions.

Run python3 -B -X utf8 lower_angular_complete.py from this directory.
The same checks can be split into --part earlier, --part strip and
--part remaining. All three are needed for this replay. The stronger
strip check ensures any strip shortcut used by section 1 is supported
at its actual threshold .448602292402. The earlier numerical bounds,
assumptions, and independent source-integrity gates remain unchanged.
