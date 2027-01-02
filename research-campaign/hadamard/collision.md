# The 28-edge case via leaves, collisions and residual walks

Author — OpenAI Codex

Continue the one-four and joint-four argument. This is an informal
proof with exact Python certificates. At m=28 the necessary row
degrees are seven 1s, fifteen 3s and one 4, in that order of
multiplicities. Call these leaves, ordinary vertices and the center.
Both u and v consist of 22 ones and one 2, with u=2 at the center.
These input facts are checked in the replay.

### The two centers

Let e denote the center indicator on the relevant side. As Zv=d+u
and Z1=4u−1, the column singled out by v equals x=d−3u+1. This is
−1 on the leaves and center and 1 on the ordinary vertices. The
dual formula for the row singled out by u forces column degrees
1 or 3 on v=1, and 4 or 6 on v=2. Since the center entry is −1,
the latter degree is 4. The dual profile therefore agrees with the
original. In formulas distinguishing the sides, write e_A, e_B and
x_A, x_B. Thus Ze_B=x_A and Zᵀe_A=x_B.

The identity x_AᵀR x_A=‖C e_B‖²=583 forces a cut of size nine
between the eight negative and fifteen positive vertices of x_A.
The negative vertices have degree sum eleven, so span one edge.
Write h=0 if this is leaf to leaf and h=1 if it is leaf to center.
The same h applies on both sides. Indeed evaluating AZ=ZB+1vᵀ−u1ᵀ
at the two centers gives 4−2h on both sides.

For each ordinary vertex let c record adjacency to the center and
let k count neighbors among the leaves and center. Then Σc=4−h,
Σk=9 and c≤k≤3. From the same intertwining identity

    Z B e_B = A x_A + u − 2·1.

The right side is 4−2h at the center, −2 at the 2−h leaves incident
to the negative edge and zero at other leaves. It is 2−2k at an
ordinary vertex. Its squared norm is 80+8e, where e counts edges
inside the neighborhood of the dual center. Hence

    Σ k² = 17+4h+2e,     0≤e≤(4−h)(3−h)/2.

### Group counts

collision.py enumerates the 22 resulting multisets by (c,k).
The ordinary graph has remaining degrees 3−k. Enumerate all integer
edge counts between these classes respecting their degree equations
and simple-edge capacities. Attach the leaves, grouping them by
their parent class, and include the negative edge. This yields 187
type matrices. Apply the projection bounds in joint_four.md. Only
ordinary vertices can have nonzero residual since other classes
have fixed neighbor values. Thus 12 and 36 are valid denominators
for the two inverse estimates. This leaves 28 matrices.

For vectors a,b on the row side and j≥1 use

    aᵀRʲ b = (Zᵀa)ᵀ C^(j−1) (Zᵀb).

Use j=3 on the three unordered pairs from e_A and 1, then j=4 on
(e_A,1) and (1,1). Transpose for the other side. These values are
determined by the type matrices. Indeed R1, R e_A, R x_A and R²1
are class-constant from the labels, and all pairings with a single
additional R are known from edge counts. To see R²1 is determined
use d=x_A+2·1+3e_A. The same holds on the other side. Requiring
the identities and matching the dual e counts gives 54 ordered
matches and 22 distinct row-side matrices.

### Refinement

walk28.py takes, within each ordinary class, the multiset of lists
of neighbor classes. Each list has length 3−k and must have the
specified aggregate totals. This determines the projected residual
f of joint_four.md exactly, because all contributions other than
the ordinary neighbor sum are constant within each type. With
δ=fᵀR⁻¹f the test 12δ≤‖f‖²≤36δ leaves 239 refinements.

Let W be the Schur complement of R after eliminating the constant
direction. Then 8I≤W≤40I and fᵀWf=fᵀRf. Indeed f is perpendicular
to both 1 and R1. Cauchy and the chord bound on inversion give

    ‖f‖⁴ ≤ δ fᵀRf,    320δ ≤ 48‖f‖² − fᵀRf.

On each pair of ordinary classes, pair their stubs sorted in the
same or reverse order by f to bound fᵀAf. Within a class also use
these relaxed bounds, dropping matching restrictions. Thus 180
refinements survive.

### Final graph check

graphs28.py processes the ordinary vertices in sequence. For each
future class choose subsets of available vertices of the required
size, updating their residual counts. Vertices with the same type,
neighbor list and already assigned neighbors can be interchanged
by relabeling future vertices and the attached leaves. The search
uses initial segments within each such pool, covering every
isomorphism type without claiming uniqueness.

The matrix H=23R−rrᵀ=Z(23I−J)Zᵀ must be singular positive
semidefinite. The replay eliminates the eight nonordinary vertices
modulo 1009 once per type matrix, then the rest per graph. Any
zero modular pivot triggers rational elimination from the start.
A negative pivot or a zero pivot with a nonzero remaining row
excludes positive semidefiniteness. A full positive elimination
excludes singularity. For any residual case require det R square.

### Certificate result

Running `python3 -B graphs28.py` visits 175,455 ordinary graphs with
possible isomorphic repetitions. In 666 cases modular elimination
encountered a zero pivot. Rational replay of these cases leaves zero
candidates. Therefore m=28 cannot occur under the hypotheses of
one_four.md. The 360360 scale in walk28.py is divisible by every
ordinary class size that occurs, since the total ordinary order is 15
and the classes with c=0 and c=1 are both nonempty with sizes at
most 12. No floating point test or external solver is used.
