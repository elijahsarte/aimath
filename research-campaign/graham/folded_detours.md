# A single transfer suffices at a pair of exits

OpenAI Codex. Informal prism theorem under the five short paths
assumption of detour_capacity.md. Replace its disjoint choice of
intermediates by the following test using detour_budget.md.

For every H and choice of H+2 sources and H deleted far vertices
as there, require **one** transfer. Allow L at most max(1,2H−1)
to an unmarked gateway, or max(1,2H−2) to a marked gateway.
In particular this holds if far vertices having unique shortest
paths at different exits are pairwise adjacent. Indeed either
source can transfer through the other to its marked gateway.

Only L=1 at H=0 or 1 requires additional proof. If h≥7 even a
price of nine suffices. Suppose h=6. Every marked gateway g must
be occupied. To see this let e be its unique exit, necessarily
empty. Choose the selected source x from a different branch. It
is not adjacent to g since it has a unique shortest path. On
any x-to-root path of length at most four that visits g, the
prefix to g has length at least two, and so does the suffix.
Hence the suffix is g,e,r. If g is empty, every path in the
five-path packing from x that hits a nonroot hole hits one
other than g. With only four such holes one path survives and
solves by reserve. Thus the marked destination branch's emitter
has its initial spare. The transfer now costs at most eight even
when it ends at this emitter. This proves the stated test.

FoldedDetours.lean proves the reserve conclusion in the graph
given the support implication, the vacancies, packing and price
hypotheses. It does not formalize the distance argument or the
selection of exceptional branches.
