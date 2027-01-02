# Realizing overlaps by actual ordinary neighbors

OpenAI Codex. Informal refinement of slot_overlap.md. Before
individual masks are fixed, prescribe the ordinary degrees in
{1,3,5}, the exceptional residual degrees r, ordinary masses M,
allowed ordinary walk sums V, and the ordinary energy E. This
projection admits an exact test including simple graph completion
on ordinary vertices.

For each exceptional site j the integer

    pⱼ = (Mⱼ−4rⱼ)/6

counts degree-three neighbors once and degree-five neighbors
twice. Enumerate the actual degree-five neighbors. If j takes
fⱼ such neighbors it needs pⱼ−2fⱼ degree-three neighbors and
rⱼ−pⱼ+fⱼ leaves. The leaves can be tested by their total demand
since each can serve only one site. Unused leaves contribute one
to the ordinary residual degree list.

For an ordinary vertex whose exceptional neighborhood is S,
its contribution to qⱼ from slot_overlap.md, for each j in S, is

    tⱼ Σᵢ∈S tᵢ − 1.

Subtract these contributions for the chosen degree-five vertices.
Realize each remaining degree-three vertex with nonempty S by
taking a set of size at most three containing the first site
with unmet demand. This loses no assignment since ordinary vertices
of equal degree are interchangeable here. While that first site
remains unmet, order its incident sets nondecreasingly. A site
with x remaining neighbors of degree three can change q by at
most 2x. Prune its candidate set accordingly. Track the signed
pair target T by subtracting half of the total q contribution
at each step. Require T=0 and every demand met at termination.
By the identity for 32T, this enforces the energy exactly.

Finally append unused degree-three vertices and test the residual
degree list by Havel–Hakimi. All outstanding edges are between
ordinary vertices, so this last test is exact at the level of
the projection. Individual mask and sign restrictions are still
tested by the inherited downstream filters.

For strictness take seven ordinary vertices of degree three,
r=(1,1,1,0,0), M=10r, V=(2,−2,2,0,0), and E=572. This passes
balance and overlap with q=(1,2,1,0,0). The second negative site
must share its unique ordinary neighbor with both other negatives,
forcing them to share that neighbor as well. This contradicts
q₀=1.

Run python3 -B slot_residual_audit.py for labeled comparisons
and the strictness example. Run python3 -B stub_exact.py 14
--residual for the integrated filter. This is a necessary test
for the full problem. No new profile exclusion follows solely
from the abstract strictness example.
